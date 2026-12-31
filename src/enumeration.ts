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
  loweredEager,
  loweredGuardedSet,
  loweredGuardedValidSet,
  withControlDep,
  type LowerContext,
  type LoweredExpr,
} from "./definedness.js";
import {
  qBinop,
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

function isTotalLowerBound(
  c: TExpr,
  v: string,
  mentionsVar: (e: TExpr, name: string) => boolean,
  resolveTy?: (ty: Ty | undefined) => Ty | undefined,
): boolean {
  if (c.kind !== "binop") return false;
  const op = c.op as string;
  const left = c.left as TExpr;
  const right = c.right as TExpr;
  return (
    ((op === "<=" || op === "<") && isVarNamed(right, v) && !mentionsVar(left, v) && isTotalExpr(left, resolveTy)) ||
    ((op === ">=" || op === ">") && isVarNamed(left, v) && !mentionsVar(right, v) && isTotalExpr(right, resolveTy))
  );
}

/**
 * True iff `c` is a single total one-sided integer bound on `v` that is
 * provably satisfiable over `vTy` (`lo <= v` / `lo < v` for `int`/`nat`,
 * and `v <= hi` / `v < hi` for `int`).
 */
function isProvablySatisfiableSingleBound(
  c: TExpr,
  v: string,
  vTy: Ty,
  mentionsVar: (e: TExpr, name: string) => boolean,
  resolveTy?: (ty: Ty | undefined) => Ty | undefined,
): boolean {
  if (c.kind !== "binop") return false;
  if (isTotalLowerBound(c, v, mentionsVar, resolveTy)) return true;

  if (vTy.kind === "nat") {
    // An upper bound like `i < 0` can be unsatisfiable over `nat`.
    return false;
  }

  const op = c.op as string;
  const left = c.left as TExpr;
  const right = c.right as TExpr;
  const isUpper =
    ((op === "<" || op === "<=") && isVarNamed(left, v) && !mentionsVar(right, v) && isTotalExpr(right, resolveTy)) ||
    ((op === ">" || op === ">=") && isVarNamed(right, v) && !mentionsVar(left, v) && isTotalExpr(left, resolveTy));
  return isUpper;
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
      if (restAllTotal && isTotalExpr(c, resolveTy)) {
        prefixExprs.push(c);
        continue;
      }
    }
    rest.push(c);
    if (!isTotalExpr(c, resolveTy)) {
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

function canHoistNonTotalDomain(
  v: string,
  vTy: Ty,
  rest: readonly TExpr[],
  targetIdx: number,
  mentionsVar: (e: TExpr, name: string) => boolean,
  resolveTy?: (ty: Ty | undefined) => Ty | undefined,
): boolean {
  if (targetIdx === 0) return true;
  if (targetIdx === 1 && isProvablySatisfiableSingleBound(rest[0], v, vTy, mentionsVar, resolveTy)) {
    return true;
  }
  return false;
}

function crossedAllTotal(
  rest: readonly TExpr[],
  maxIdx: number,
  chosen: ReadonlySet<number>,
  resolveTy?: (ty: Ty | undefined) => Ty | undefined,
): boolean {
  for (let i = 0; i < maxIdx; i++) {
    if (!chosen.has(i) && !isTotalExpr(rest[i], resolveTy)) return false;
  }
  return true;
}

const I64_MIN = -9223372036854775808n;
const I64_MAX = 9223372036854775807n;

function canIncSafely(expr: QExpr): boolean {
  if (expr.kind !== "int") return false;
  try {
    return BigInt(expr.value) < I64_MAX;
  } catch {
    return false;
  }
}

function canDecSafely(expr: QExpr, hiLenObj: LoweredExpr | null): boolean {
  if (hiLenObj !== null) return true;
  if (expr.kind !== "int") return false;
  try {
    return BigInt(expr.value) > I64_MIN;
  } catch {
    return false;
  }
}

interface RawConjunctionResult {
  readonly domain: LoweredExpr;
  readonly residual: TExpr[];
  readonly nonNegativeGuaranteed: boolean;
  readonly indicesOf?: QExpr;
}

function extractConjunctionDomain(
  v: string,
  vTy: Ty,
  rest: readonly TExpr[],
  mode: EnumerationMode,
  ctx: LowerContext,
  ops: EnumerationOps,
): RawConjunctionResult | null {
  const resTy = (ty: Ty | undefined): Ty | undefined => (ops.resolveTy ? ops.resolveTy(ty) : ty);
  const resolvedVTy = resTy(vTy) ?? vTy;

  let lo: LoweredExpr | null = null;
  let loStrict = false;
  let loIdx = -1;
  let hi: LoweredExpr | null = null;
  let hiStrict = false;
  let hiIdx = -1;
  let hiLenObj: LoweredExpr | null = null;
  let intrinsicNatZero = false;

  let eqL: LoweredExpr | null = null;
  let eqIdx = -1;

  let collDomain: LoweredExpr | null = null;
  let collIdx = -1;

  const completeNatUpperBound = (idx: number): void => {
    // Intrinsic `nat` zero: the first normalized upper bound completes `[0, hi']`
    // if no lower bound has been seen yet — unless the immediately following
    // conjunct is a total lower bound (e.g. `r <= n && n <= r` stays `n.to(n)`
    // instead of widening to `0.to(n)`), while partial lower bounds stay residual.
    if (lo === null && hi !== null && resolvedVTy.kind === "nat") {
      if (idx + 1 < rest.length && isTotalLowerBound(rest[idx + 1], v, ops.mentionsVar, ops.resolveTy)) {
        return;
      }
      lo = { expr: qInt("0"), wf: null, isTotal: true, untrusted: false };
      intrinsicNatZero = true;
    }
  };

  const chosenSoFar = (): Set<number> => {
    const s = new Set<number>();
    if (loIdx >= 0) s.add(loIdx);
    if (hiIdx >= 0) s.add(hiIdx);
    return s;
  };

  const canUseAt = (
    idx: number,
    exprs: readonly TExpr[],
    chosen: ReadonlySet<number>,
  ): boolean => {
    // Obligation 2 (quantifiers): never cross an unchosen non-total conjunct before a domain bound.
    if (mode === "quantifier" && !crossedAllTotal(rest, idx, chosen, ops.resolveTy)) {
      return false;
    }
    // Domain safety (both obligations): never hoist a non-total domain expr past an unsafe prefix.
    if (exprs.every(e => isTotalExpr(e, ops.resolveTy))) return true;
    return canHoistNonTotalDomain(v, resolvedVTy, rest, idx, ops.mentionsVar, ops.resolveTy);
  };

  const lowerUpperStrict = (boundExpr: TExpr): { hi: LoweredExpr; lenObj: LoweredExpr | null } => {
    if (boundExpr.kind === "field" && boundExpr.field === "length" && resTy((boundExpr.obj as TExpr).ty)?.kind === "array") {
      const objL = ops.lower(boundExpr.obj as TExpr, ctx);
      return {
        hi: loweredEager(qMethod(objL.expr, "length", []), [objL]),
        lenObj: objL,
      };
    }
    return {
      hi: ops.lower(boundExpr, ctx),
      lenObj: null,
    };
  };

  const arrayToSet = (arrL: LoweredExpr): LoweredExpr => {
    const sB = ops.binders.create("_s");
    const elB = ops.binders.create("_el");
    return {
      expr: qMethod(arrL.expr, "foldl", [
        qCallGlobal("Set", []),
        qLambda([sB, elB], qMethod(qVar(sB), "union", [qCallGlobal("Set", [qVar(elB)])])),
      ]),
      wf: arrL.wf,
      isTotal: arrL.isTotal,
      untrusted: arrL.untrusted,
    };
  };

  const emptyChosen = new Set<number>();

  for (let idx = 0; idx < rest.length; idx++) {
    const c = rest[idx];

    // Obligation 2: once an unchosen non-total conjunct appears in `rest`, no later
    // conjunct may be chosen as a quantifier domain bound.
    if (mode === "quantifier" && !crossedAllTotal(rest, idx, chosenSoFar(), ops.resolveTy)) {
      break;
    }

    // Disjunction inside a conjunction (e.g. `findContiguous` or `(i === 0 || i === 1) && ...`).
    if (c.kind === "binop" && c.op === "||") {
      if (mode !== "quantifier" || crossedAllTotal(rest, idx, emptyChosen, ops.resolveTy)) {
        const disj = planDisjunction(v, resolvedVTy, c, mode, ctx, ops);
        if (disj) {
          const usable =
            disj.domain.isTotal ||
            canHoistNonTotalDomain(v, resolvedVTy, rest, idx, ops.mentionsVar, ops.resolveTy);
          if (usable) {
            const remaining = rest.flatMap((r, j) => (j === idx ? disj.residual : [r]));
            return {
              domain: disj.domain,
              residual: remaining,
              nonNegativeGuaranteed: disj.nonNegativeGuaranteed,
            };
          }
        }
      }
      continue;
    }

    if (c.kind === "binop") {
      const left = c.left as TExpr;
      const right = c.right as TExpr;
      const op = c.op as string;
      const chosenForLo = hiIdx >= 0 ? new Set([hiIdx]) : emptyChosen;
      const chosenForHi = loIdx >= 0 ? new Set([loIdx]) : emptyChosen;

      if ((op === "===" || op === "==") && isVarNamed(left, v) && !ops.mentionsVar(right, v)) {
        if (canUseAt(idx, [right], emptyChosen)) {
          eqL = ops.lower(right, ctx);
          eqIdx = idx;
          break;
        }
      } else if ((op === "===" || op === "==") && isVarNamed(right, v) && !ops.mentionsVar(left, v)) {
        if (canUseAt(idx, [left], emptyChosen)) {
          eqL = ops.lower(left, ctx);
          eqIdx = idx;
          break;
        }
      } else if (op === "<=" && isVarNamed(right, v) && !ops.mentionsVar(left, v)) {
        if (lo === null && canUseAt(idx, [left], chosenForLo)) {
          lo = ops.lower(left, ctx);
          loStrict = false;
          loIdx = idx;
        }
      } else if (op === "<" && isVarNamed(right, v) && !ops.mentionsVar(left, v)) {
        if (lo === null && canUseAt(idx, [left], chosenForLo)) {
          lo = ops.lower(left, ctx);
          loStrict = true;
          loIdx = idx;
        }
      } else if (op === ">=" && isVarNamed(left, v) && !ops.mentionsVar(right, v)) {
        if (lo === null && canUseAt(idx, [right], chosenForLo)) {
          lo = ops.lower(right, ctx);
          loStrict = false;
          loIdx = idx;
        }
      } else if (op === ">" && isVarNamed(left, v) && !ops.mentionsVar(right, v)) {
        if (lo === null && canUseAt(idx, [right], chosenForLo)) {
          lo = ops.lower(right, ctx);
          loStrict = true;
          loIdx = idx;
        }
      } else if (op === "<" && isVarNamed(left, v) && !ops.mentionsVar(right, v)) {
        if (hi === null && canUseAt(idx, [right], chosenForHi)) {
          const upper = lowerUpperStrict(right);
          hi = upper.hi;
          hiStrict = true;
          hiIdx = idx;
          hiLenObj = upper.lenObj;
          completeNatUpperBound(idx);
        }
      } else if (op === "<=" && isVarNamed(left, v) && !ops.mentionsVar(right, v)) {
        if (hi === null && canUseAt(idx, [right], chosenForHi)) {
          hi = ops.lower(right, ctx);
          hiStrict = false;
          hiIdx = idx;
          completeNatUpperBound(idx);
        }
      } else if (op === ">" && isVarNamed(right, v) && !ops.mentionsVar(left, v)) {
        if (hi === null && canUseAt(idx, [left], chosenForHi)) {
          const upper = lowerUpperStrict(left);
          hi = upper.hi;
          hiStrict = true;
          hiIdx = idx;
          hiLenObj = upper.lenObj;
          completeNatUpperBound(idx);
        }
      } else if (op === ">=" && isVarNamed(right, v) && !ops.mentionsVar(left, v)) {
        if (hi === null && canUseAt(idx, [left], chosenForHi)) {
          hi = ops.lower(left, ctx);
          hiStrict = false;
          hiIdx = idx;
          completeNatUpperBound(idx);
        }
      } else if (
        (op === "<=" || op === "<") &&
        left.kind === "binop" &&
        left.op === "+" &&
        !ops.mentionsVar(right, v)
      ) {
        const ll = left.left as TExpr;
        const lr = left.right as TExpr;
        let offset: TExpr | null = null;
        if (isVarNamed(ll, v) && !ops.mentionsVar(lr, v)) offset = lr;
        else if (isVarNamed(lr, v) && !ops.mentionsVar(ll, v)) offset = ll;
        if (offset && hi === null && canUseAt(idx, [right, offset], chosenForHi)) {
          const r = ops.lower(right, ctx);
          const off = ops.lower(offset, ctx);
          hi = loweredEager(qBinop("-", r.expr, off.expr), [r, off]);
          hiStrict = op === "<";
          hiIdx = idx;
          completeNatUpperBound(idx);
        }
      } else if (op === "in" && isVarNamed(left, v) && !ops.mentionsVar(right, v)) {
        if (canUseAt(idx, [right], emptyChosen)) {
          const rTy = resTy(right.ty);
          if (rTy?.kind === "set") {
            collDomain = ops.lower(right, ctx);
            collIdx = idx;
            break;
          }
          if (rTy?.kind === "map") {
            const m = ops.lower(right, ctx);
            collDomain = loweredEager(qMethod(m.expr, "keys", []), [m]);
            collIdx = idx;
            break;
          }
          if (rTy?.kind === "array") {
            collDomain = arrayToSet(ops.lower(right, ctx));
            collIdx = idx;
            break;
          }
        }
      }

      if (lo !== null && hi !== null) break;
    }

    if (c.kind === "call") {
      const bid = (c as { builtinId?: string }).builtinId;
      const fnE = c.fn as TExpr;
      const args = c.args as TExpr[];
      if (
        (bid === "set.has" || bid === "map.has" || bid === "array.includes") &&
        fnE.kind === "field" &&
        args.length === 1 &&
        isVarNamed(args[0], v) &&
        !ops.mentionsVar(fnE.obj as TExpr, v)
      ) {
        const obj = fnE.obj as TExpr;
        if (canUseAt(idx, [obj], emptyChosen)) {
          const objL = ops.lower(obj, ctx);
          if (bid === "set.has") {
            collDomain = objL;
            collIdx = idx;
            break;
          }
          if (bid === "map.has") {
            collDomain = loweredEager(qMethod(objL.expr, "keys", []), [objL]);
            collIdx = idx;
            break;
          }
          if (bid === "array.includes") {
            collDomain = arrayToSet(objL);
            collIdx = idx;
            break;
          }
        }
      }
    }
  }

  if (eqL !== null) {
    const residual = rest.filter((_, i) => i !== eqIdx);
    return {
      domain: loweredEager(qCallGlobal("Set", [eqL.expr]), [eqL]),
      residual,
      nonNegativeGuaranteed: false,
    };
  }

  if (collDomain !== null) {
    const residual = rest.filter((_, i) => i !== collIdx);
    return {
      domain: collDomain,
      residual,
      nonNegativeGuaranteed: false,
    };
  }

  if (lo === null && hi !== null && resolvedVTy.kind === "nat") {
    lo = { expr: qInt("0"), wf: null, isTotal: true, untrusted: false };
    intrinsicNatZero = true;
  }

  if (lo !== null && hi !== null) {
    const residual = rest.filter((_, i) => i !== loIdx && i !== hiIdx);
    const isZeroLo = !loStrict && lo.expr.kind === "int" && lo.expr.value === "0";
    if (isZeroLo && hiStrict && hiLenObj !== null) {
      return {
        domain: loweredEager(qMethod(hiLenObj.expr, "indices", []), [lo, hiLenObj]),
        residual,
        nonNegativeGuaranteed: true,
        indicesOf: hiLenObj.expr,
      };
    }
    const loExpr = loStrict ? qBinop("+", lo.expr, qInt("1")) : lo.expr;
    const hiExpr = hiStrict ? qBinop("-", hi.expr, qInt("1")) : hi.expr;
    const rangeExpr = qMethod(loExpr, "to", [hiExpr]);
    // Compare raw endpoints before `+ 1` / `- 1` on strict bounds so empty domains
    // at `i64::MIN` (`n - 1`) or `i64::MAX` (`lo + 1`) never overflow in Rust.
    const needsGuard =
      (loStrict && !canIncSafely(lo.expr)) ||
      (hiStrict && !canDecSafely(hi.expr, hiLenObj));
    const domExpr = needsGuard
      ? qIf(qBinop("<", lo.expr, hi.expr), rangeExpr, qCallGlobal("Set", []))
      : rangeExpr;
    const nonNeg = intrinsicNatZero || isZeroLo || (loStrict && lo.expr.kind === "int" && lo.expr.value === "0");
    return {
      domain: loweredEager(domExpr, [lo, hi]),
      residual,
      nonNegativeGuaranteed: nonNeg,
    };
  }

  return null;
}

function planConjunction(
  v: string,
  vTy: Ty,
  conjuncts: readonly TExpr[],
  mode: EnumerationMode,
  ctx: LowerContext,
  ops: EnumerationOps,
): DomainPlan | null {
  const { prefixExprs, rest } = factorPrefix(v, conjuncts, ops.mentionsVar, ops.resolveTy);

  if (mode === "result") {
    // In result mode under FULL_WF_CTX, controlDep is already true, so we only
    // lower `prefixExprs` if the extracted domain is non-total and needs guarding.
    const res = extractConjunctionDomain(v, vTy, rest, mode, ctx, ops);
    if (!res) return null;
    const prefix = res.domain.isTotal ? [] : lowerPrefixSeq(prefixExprs, ctx, ops).lowered;
    return {
      prefix,
      domain: res.domain,
      residual: res.residual,
      nonNegativeGuaranteed: res.nonNegativeGuaranteed,
      ...(res.indicesOf ? { indicesOf: res.indicesOf } : {}),
    };
  }

  const { lowered: prefix, afterCtx } = lowerPrefixSeq(prefixExprs, ctx, ops);
  const res = extractConjunctionDomain(v, vTy, rest, mode, afterCtx, ops);
  if (!res) return null;
  return {
    prefix,
    domain: res.domain,
    residual: res.residual,
    nonNegativeGuaranteed: res.nonNegativeGuaranteed,
    ...(res.indicesOf ? { indicesOf: res.indicesOf } : {}),
  };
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
