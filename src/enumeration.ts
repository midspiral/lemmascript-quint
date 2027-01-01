/**
 * Finite-domain enumeration algebra for LemmaScript -> Quint contract emission.
 *
 * Unifies result-oracle (`_valid`) and quantifier (`forall`/`exists`) domain
 * planning while enforcing their two distinct correctness obligations:
 *
 *   1. Result enumeration (`mode: "result"`):
 *      The extracted domain must cover every admissible result and be safe to
 *      evaluate under its guard prefix; `_valid` filters every candidate through
 *      the complete, ordered, definedness-guarded `_ensures`.
 *
 *   2. Quantifier enumeration (`mode: "quantifier"`):
 *      Additionally, restricting the quantifier to the extracted domain must
 *      preserve definedness for excluded values: any unchosen conjunct crossed
 *      before a chosen domain bound must be syntactically total.
 *
 * Reuses already-lowered `LoweredExpr`s for `prefix` and `domain` so no second
 * traversal is required to compute domain definedness or untrusted dependence.
 *
 * See DESIGN_DEFINEDNESS.md for the proofs and counterexamples.
 */

import {
  chainLoweredAnd,
  combineAnd,
  FULL_WF_CTX,
  isTotalExpr,
  loweredAtom,
  loweredEager,
  loweredGuardedSet,
  loweredGuardedValidSet,
  withControlDep,
  type LowerContext,
  type LoweredExpr,
} from "./definedness.js";
import {
  qBinop,
  qBlock,
  qCallGlobal,
  qIf,
  qInt,
  qLambda,
  qMethod,
  qVar,
  type BinderFactory,
  type QExpr,
} from "./quint-ir.js";
import type { TExpr, Ty } from "./typed-info.js";

export type EnumerationMode = "result" | "quantifier";

export interface DomainPlan {
  /** Already-lowered v-free guards factored ahead of domain construction (in order). */
  readonly prefix: readonly LoweredExpr[];
  /** Already-lowered finite Set[T] domain for v, safe to evaluate under `prefix`. */
  readonly domain: LoweredExpr;
  /** Remaining unabsorbed conjuncts in original relative order, to be lowered in v's scope. */
  readonly residual: readonly TExpr[];
  /** True when `domain` is statically guaranteed to yield only values >= 0 (e.g. `xs.indices()` or intrinsic `nat` `0.to(...)`). */
  readonly nonNegativeGuaranteed: boolean;
  /** When `domain` is `arr.indices()`, holds `arr` so body lookups `arr[v]` omit tautological bounds checks. */
  readonly indicesOf?: QExpr;
}

export interface EnumerationOps {
  lower(e: TExpr, ctx: LowerContext): LoweredExpr;
  mentionsVar(e: TExpr, v: string): boolean;
  resolveTy?(ty: Ty | undefined): Ty | undefined;
  inferExprTy?(e: TExpr): Ty | undefined;
  readonly binders: BinderFactory;
}

export function splitAnd(e: TExpr): TExpr[] {
  if (e.kind === "binop" && e.op === "&&") {
    return [...splitAnd(e.left as TExpr), ...splitAnd(e.right as TExpr)];
  }
  return [e];
}

function splitOr(e: TExpr): TExpr[] {
  if (e.kind === "binop" && e.op === "||") {
    return [...splitOr(e.left as TExpr), ...splitOr(e.right as TExpr)];
  }
  return [e];
}

function isVarNamed(e: TExpr, v: string): boolean {
  return e.kind === "var" && e.name === v;
}

/** Match a symmetric pair such as v === E or v + E, in either order. */
function otherOperand(v: string, a: TExpr, b: TExpr, ops: EnumerationOps): TExpr | null {
  if (isVarNamed(a, v) && !ops.mentionsVar(b, v)) return b;
  if (isVarNamed(b, v) && !ops.mentionsVar(a, v)) return a;
  return null;
}

interface Bound {
  side: "lo" | "hi";
  value: TExpr;
  strict: boolean;
  offset?: TExpr;
}

// Orient every comparison as a < b or a <= b. Keep the source expressions
// until the domain is selected, so tentative bounds cannot emit references.
function matchBound(c: TExpr, v: string, ops: EnumerationOps): Bound | null {
  if (c.kind !== "binop") return null;
  const { op } = c;
  if (op !== "<" && op !== "<=" && op !== ">" && op !== ">=") return null;
  const reverse = op === ">" || op === ">=";
  const a = (reverse ? c.right : c.left) as TExpr;
  const b = (reverse ? c.left : c.right) as TExpr;
  const strict = op === "<" || op === ">";
  if (isVarNamed(b, v) && !ops.mentionsVar(a, v)) return { side: "lo", value: a, strict };
  if (ops.mentionsVar(b, v)) return null;
  if (isVarNamed(a, v)) return { side: "hi", value: b, strict };
  if (a.kind === "binop" && a.op === "+") {
    const offset = otherOperand(v, a.left as TExpr, a.right as TExpr, ops);
    if (offset) return { side: "hi", value: b, strict, offset };
  }
  return null;
}

/**
 * Prefix factoring law (DESIGN_DEFINEDNESS.md):
 * - Leading `v`-free conjuncts move to `prefix` unconditionally (cross nothing).
 * - Once any conjunct remains unfactored (either `v`-dependent OR a previously
 *   unfactored non-total `v`-free conjunct), a later `v`-free conjunct may move
 *   to `prefix` ONLY IF both it and EVERY unfactored conjunct crossed so far
 *   are syntactically total.
 */
export function factorPrefix(
  v: string,
  conjuncts: readonly TExpr[],
  mentionsVar: (e: TExpr, name: string) => boolean,
  resolveTy?: (ty: Ty | undefined) => Ty | undefined,
  inferExprTy?: (e: TExpr) => Ty | undefined,
): { prefixExprs: TExpr[]; rest: TExpr[] } {
  const prefixExprs: TExpr[] = [];
  const rest: TExpr[] = [];
  let restAllTotal = true;

  for (const c of conjuncts) {
    if (!mentionsVar(c, v)) {
      if (rest.length === 0) {
        prefixExprs.push(c);
        continue;
      }
      if (restAllTotal && isTotalExpr(c, resolveTy, inferExprTy)) {
        prefixExprs.push(c);
        continue;
      }
    }
    rest.push(c);
    if (!isTotalExpr(c, resolveTy, inferExprTy)) {
      restAllTotal = false;
    }
  }

  return { prefixExprs, rest };
}

function lowerPrefixSeq(
  prefixExprs: readonly TExpr[],
  ctx: LowerContext,
  ops: EnumerationOps,
): { lowered: LoweredExpr[]; afterCtx: LowerContext } {
  const lowered: LoweredExpr[] = [];
  let curCtx = ctx;
  for (const pe of prefixExprs) {
    const l = ops.lower(pe, curCtx);
    lowered.push(l);
    curCtx = withControlDep(curCtx, l.untrusted);
  }
  return { lowered, afterCtx: curCtx };
}

function isLength(e: QExpr): boolean {
  return e.kind === "method" && e.method === "length" && e.args.length === 0;
}

// Test the raw endpoints before incrementing or decrementing a strict
// endpoint. If either adjustment would overflow, the interval is empty.
function buildUnshiftedRange(l: QExpr, loStrict: boolean, r: QExpr, hiStrict: boolean): QExpr {
  const lo = loStrict ? qBinop("+", l, qInt("1")) : l;
  const hi = hiStrict ? qBinop("-", r, qInt("1")) : r;
  const range = qMethod(lo, "to", [hi]);
  return loStrict || (hiStrict && !isLength(r)) ? qIf(qBinop("<", l, r), range, qCallGlobal("Set", [])) : range;
}

function buildShiftedRange(
  lo: QExpr,
  loStrict: boolean,
  hi: QExpr,
  offset: QExpr,
  hiStrict: boolean,
  binders: BinderFactory,
): QExpr {
  // A nonnegative inclusive endpoint cannot underflow on subtraction.
  if (!hiStrict && isLength(hi)) {
    return buildUnshiftedRange(lo, loStrict, qBinop("-", hi, offset), false);
  }
  const inputs = [
    { binder: binders.create("_lo"), value: lo },
    { binder: binders.create("_hi"), value: hi },
    { binder: binders.create("_off"), value: offset },
  ];
  const [l, r, k] = inputs.map(({ binder }) => qVar(binder));
  const zero = qInt("0");

  // With k < 0, fold strictness into k before subtracting. This is safe
  // even when r - k would exceed MAX by one but r - (k + 1) fits.
  const adjusted = hiStrict ? qBinop("+", k, qInt("1")) : k;
  const negative = buildUnshiftedRange(l, loStrict, qBinop("-", r, adjusted), false);

  // With k >= 0, r - k cannot underflow for r >= 0. For negative r,
  // only l < 0 and k <= r - l can admit any point. The difference
  // of two negative endpoints fits, and this test proves r - k >= l.
  const safe = qBinop("or", qBinop(">=", r, zero),
    qBinop("and", qBinop("<", l, zero), qBinop("<=", k, qBinop("-", r, l))));
  const nonnegative = buildUnshiftedRange(l, loStrict, qBinop("-", r, k), hiStrict);
  return qBlock(inputs, qIf(qBinop("<", k, zero), negative,
    qIf(safe, nonnegative, qCallGlobal("Set", []))), 6);
}

/** Both v in C and C.has(v) / C.includes(v) produce the same domain. */
function matchMembership(c: TExpr, v: string, ops: EnumerationOps, typeOf: (e: TExpr) => Ty | undefined) {
  if (c.kind === "binop" && c.op === "in" && isVarNamed(c.left as TExpr, v)) {
    const obj = c.right as TExpr;
    if (ops.mentionsVar(obj, v)) return null;
    const kind = typeOf(obj)?.kind;
    return kind === "set" || kind === "map" || kind === "array" ? { obj, kind } : null;
  }
  if (c.kind !== "call") return null;
  const fn = c.fn as TExpr;
  const args = c.args as TExpr[];
  if (fn.kind !== "field" || args.length !== 1 || !isVarNamed(args[0], v)) return null;
  const obj = fn.obj as TExpr;
  if (ops.mentionsVar(obj, v)) return null;
  const kind = typeOf(obj)?.kind;
  if (c.builtinId === "set.has" || (kind === "set" && fn.field === "has")) return { obj, kind: "set" };
  if (c.builtinId === "map.has" || (kind === "map" && fn.field === "has")) return { obj, kind: "map" };
  if (c.builtinId === "array.includes" || (kind === "array" && fn.field === "includes")) return { obj, kind: "array" };
  return null;
}

function extractConjunctionDomain(
  v: string,
  vTy: Ty,
  rest: readonly TExpr[],
  mode: EnumerationMode,
  ctx: LowerContext,
  ops: EnumerationOps,
): Omit<DomainPlan, "prefix"> | null {
  const ty = ops.resolveTy?.(vTy) ?? vTy;
  const typeOf = ops.inferExprTy ?? ((e: TExpr) => ops.resolveTy?.(e.ty) ?? e.ty);
  const total = (e: TExpr) => isTotalExpr(e, ops.resolveTy, ops.inferExprTy);
  const lower = (e: TExpr) => ops.lower(e, ctx);

  // A partial expression may cross only a single total, satisfiable
  // one-sided bound. An upper bound alone may exclude every natural.
  const canHoistPartial = (idx: number): boolean => {
    if (idx === 0) return true;
    if (idx !== 1) return false;
    const first = matchBound(rest[0], v, ops);
    return !!first && !first.offset && (first.side === "lo" || ty.kind !== "nat") && total(first.value);
  };

  let lo: Bound | null = null;
  let hi: Bound | null = null;
  let loIdx = -1;
  let hiIdx = -1;
  let partialBound = false;
  for (let idx = 0; idx < rest.length; idx++) {
    const c = rest[idx];
    // A quantifier must account for every earlier partial conjunct. An
    // already selected endpoint may only be used with its matching bound.
    if (mode === "quantifier" && idx > 0 && !total(rest[idx - 1])) {
      if (idx - 1 !== loIdx && idx - 1 !== hiIdx) break;
      partialBound = true;
    }

    const bound = matchBound(c, v, ops);
    const point = c.kind === "binop" && (c.op === "===" || c.op === "==")
      ? otherOperand(v, c.left as TExpr, c.right as TExpr, ops) : null;
    // A nat upper bound already gives a finite range. Refine it only with
    // an existing value. Constructing a later set or computing an endpoint
    // can overflow in Rust even when the original range is empty.
    if (hi && ty.kind === "nat") {
      const value = bound?.value ?? point;
      if (value?.kind !== "var" && value?.kind !== "num" && value?.kind !== "bigint") continue;
    }
    if (bound) {
      if (bound.side === "lo" ? lo : hi) continue;
      if ((!total(bound.value) || (bound.offset && !total(bound.offset))) && !canHoistPartial(idx)) continue;
      if (bound.side === "lo") {
        lo = bound;
        loIdx = idx;
      } else {
        hi = bound;
        hiIdx = idx;
      }
      if (lo && hi) break;
      continue;
    }

    if (partialBound) continue;
    const residual = () => rest.filter((_, i) => i !== idx);
    if (c.kind === "binop" && c.op === "||") {
      const plan = planDisjunction(v, ty, c, mode, ctx, ops);
      if (plan && (plan.domain.isTotal || canHoistPartial(idx))) {
        return {
          domain: plan.domain,
          nonNegativeGuaranteed: plan.nonNegativeGuaranteed,
          residual: rest.flatMap((r, j) => j === idx ? plan.residual : [r]),
        };
      }
      continue;
    }

    if (point && (total(point) || canHoistPartial(idx))) {
      const value = lower(point);
      const domain = loweredEager(qCallGlobal("Set", [value.expr]), [value]);
      return { domain, residual: residual(), nonNegativeGuaranteed: false };
    }

    const member = matchMembership(c, v, ops, typeOf);
    if (!member || (!total(member.obj) && !canHoistPartial(idx))) continue;
    const source = lower(member.obj);
    let domain = source;
    if (member.kind === "map") {
      domain = loweredEager(qMethod(source.expr, "keys", []), [source]);
    } else if (member.kind === "array") {
      const acc = ops.binders.create("_s");
      const el = ops.binders.create("_el");
      const insert = qMethod(qVar(acc), "union", [qCallGlobal("Set", [qVar(el)])]);
      domain = loweredEager(qMethod(source.expr, "foldl", [
        qCallGlobal("Set", []), qLambda([acc, el], insert),
      ]), [source]);
    }
    return { domain, residual: residual(), nonNegativeGuaranteed: false };
  }

  if (!hi || (!lo && ty.kind !== "nat")) return null;
  const residual = rest.filter((_, i) => i !== loIdx && i !== hiIdx);
  const l = lo ? lower(lo.value) : loweredAtom(qInt("0"));
  const loStrict = lo?.strict ?? false;
  const zero = l.expr.kind === "int" && l.expr.value === "0";
  const upper = hi.value;
  if (zero && !loStrict && hi.strict && !hi.offset && upper.kind === "field" &&
      upper.field === "length" && typeOf(upper.obj as TExpr)?.kind === "array") {
    const arr = lower(upper.obj as TExpr);
    return {
      domain: loweredEager(qMethod(arr.expr, "indices", []), [l, arr]),
      residual, nonNegativeGuaranteed: true, indicesOf: arr.expr,
    };
  }

  const r = lower(upper);
  const k = hi.offset ? lower(hi.offset) : null;
  const range = k
    ? buildShiftedRange(l.expr, loStrict, r.expr, k.expr, hi.strict, ops.binders)
    : buildUnshiftedRange(l.expr, loStrict, r.expr, hi.strict);
  return { domain: loweredEager(range, k ? [l, r, k] : [l, r]), residual, nonNegativeGuaranteed: zero };
}

function planConjunction(
  v: string,
  vTy: Ty,
  conjuncts: readonly TExpr[],
  mode: EnumerationMode,
  ctx: LowerContext,
  ops: EnumerationOps,
): DomainPlan | null {
  const { prefixExprs, rest } = factorPrefix(v, conjuncts, ops.mentionsVar, ops.resolveTy, ops.inferExprTy);

  if (mode === "result") {
    // In result mode under FULL_WF_CTX, controlDep is already true, so we only
    // lower `prefixExprs` if the extracted domain is non-total and needs guarding.
    const res = extractConjunctionDomain(v, vTy, rest, mode, ctx, ops);
    if (!res) return null;
    const prefix = res.domain.isTotal ? [] : lowerPrefixSeq(prefixExprs, ctx, ops).lowered;
    return { prefix, ...res };
  }

  const { lowered: prefix, afterCtx } = lowerPrefixSeq(prefixExprs, ctx, ops);
  const res = extractConjunctionDomain(v, vTy, rest, mode, afterCtx, ops);
  return res ? { prefix, ...res } : null;
}

/**
 * Plan a disjunction `B_1 || ... || B_k`.
 *
 * - For `mode === "result"` (`_valid`):
 *   Prefer unconditional total covers when a branch's domain is total; guard
 *   each branch with non-empty prefix `P` and partial domain `D` as
 *   `if (wf(P) and P and wf(D)) D else Set()`. Decline unguarded partial branches.
 *
 * - For `mode === "quantifier"`:
 *   Require every branch to have both a syntactically total domain `D` and a
 *   syntactically total prefix `P` (failing closed on partial domains inside
 *   quantifier disjunctions).
 */
function planDisjunction(
  v: string,
  vTy: Ty,
  expr: TExpr,
  mode: EnumerationMode,
  ctx: LowerContext,
  ops: EnumerationOps,
): DomainPlan | null {
  const branches = splitOr(expr);
  if (branches.length < 2) return null;

  const branchDomains: LoweredExpr[] = [];
  let allExact = true;
  let allNonNeg = true;

  for (const branch of branches) {
    const bp = planConjunction(v, vTy, splitAnd(branch), mode, ctx, ops);
    if (!bp) return null;

    if (mode === "quantifier") {
      // Quantifier disjunctions require total branch domains and total branch prefixes.
      const prefixAllTotal = bp.prefix.every(p => p.isTotal);
      if (!bp.domain.isTotal || !prefixAllTotal) {
        return null;
      }
      if (bp.prefix.length > 0 && bp.residual.length === 0) {
        branchDomains.push(loweredGuardedSet(chainLoweredAnd(bp.prefix), bp.domain));
      } else {
        branchDomains.push(bp.domain);
        if (bp.prefix.length > 0 || bp.residual.length > 0) allExact = false;
      }
    } else {
      // Result mode (`_valid`): prefer unconditional total covers; guard partial branches
      // with non-empty prefix using full definedness `if (wf(P) and P and wf(D)) D else Set()`.
      if (bp.domain.isTotal) {
        branchDomains.push(bp.domain);
        if (bp.prefix.length > 0 || bp.residual.length > 0) allExact = false;
      } else {
        if (bp.prefix.length === 0) {
          return null;
        }
        branchDomains.push(loweredGuardedValidSet(bp.prefix, bp.domain));
        if (bp.residual.length > 0) allExact = false;
      }
    }

    if (!bp.nonNegativeGuaranteed) allNonNeg = false;
  }

  let acc = branchDomains[0];
  for (let i = 1; i < branchDomains.length; i++) {
    const next = branchDomains[i];
    acc = {
      expr: qMethod(acc.expr, "union", [next.expr]),
      wf: combineAnd([acc.wf, next.wf]),
      isTotal: acc.isTotal && next.isTotal,
      untrusted: acc.untrusted || next.untrusted,
    };
  }

  return {
    prefix: [],
    domain: acc,
    residual: allExact ? [] : [expr],
    nonNegativeGuaranteed: allNonNeg,
  };
}

/**
 * Plan finite-domain enumeration for quantifier `guard` (Obligation 2).
 */
export function planQuantifierDomain(
  v: string,
  vTy: Ty,
  guard: TExpr,
  ctx: LowerContext,
  ops: EnumerationOps,
): DomainPlan | null {
  if (guard.kind === "binop" && guard.op === "||") {
    return planDisjunction(v, vTy, guard, "quantifier", ctx, ops);
  }
  return planConjunction(v, vTy, splitAnd(guard), "quantifier", ctx, ops);
}

/**
 * Plan finite-domain enumeration for a function's ordered `//@ ensures` clauses
 * (`_valid`, Obligation 1). Treats `[e_0, ..., e_{m-1}]` as an ordered conjunction
 * and guards every accepted partial domain under full definedness
 * `if (wf(P) and P and wf(D)) D else Set()`.
 */
export function planResultDomain(
  returnTy: Ty,
  ensures: readonly TExpr[],
  ops: EnumerationOps,
): LoweredExpr | null {
  const resolvedRetTy = (ops.resolveTy ? ops.resolveTy(returnTy) : returnTy) ?? returnTy;
  if (resolvedRetTy.kind === "bool") {
    return {
      expr: qCallGlobal("Set", [
        { kind: "bool", value: true },
        { kind: "bool", value: false },
      ]),
      wf: null,
      isTotal: true,
      untrusted: false,
    };
  }
  if (resolvedRetTy.kind !== "int" && resolvedRetTy.kind !== "nat") return null;
  if (ensures.length === 0) return null;

  const flat = ensures.flatMap(splitAnd);
  const plan = planConjunction("\\result", resolvedRetTy, flat, "result", FULL_WF_CTX, ops);
  if (!plan) return null;

  if (!plan.domain.isTotal) {
    return loweredGuardedValidSet(plan.prefix, plan.domain);
  }
  return plan.domain;
}
