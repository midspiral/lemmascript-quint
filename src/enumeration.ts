/**
 * Finite-domain enumeration algebra for LemmaScript -> Quint contract emission.
 *
 * Three explicit stages over a pure AST plan (zero lowering before Stage 3):
 *
 *   1. Reference translation (`translateConjunction` / `translateDisjunction`):
 *      Discovers the first safe finite cover, enforcing Obligation 1 (result
 *      coverage) and Obligation 2 (quantifier excluded-value definedness).
 *
 *   2. Domain optimization (`optimizePlan`, toggleable via `ops.optimizeDomains`):
 *      Pure `RawPlan -> RawPlan` rewrites replacing an existing finite range
 *      with a cheaper equivalent domain under explicit applicability and
 *      definedness/overflow-safety preconditions.
 *
 *   3. Emission (`emitPlan`):
 *      Single lowering pass calling `ops.lower` once on the chosen plan,
 *      producing canonical `arr.indices()`, overflow-safe intervals,
 *      `nonNegativeGuaranteed`, and definedness guards (`TRUSTED_CTX` vs `FULL_WF_CTX`).
 *
 * See DESIGN_DEFINEDNESS.md for proofs and counterexamples.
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
  TRUSTED_CTX,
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
  /** True when `domain` is statically guaranteed to yield only values >= 0 (e.g. `xs.indices()` or `0.to(...)`). */
  readonly nonNegativeGuaranteed: boolean;
  /** When `domain` is `arr.indices()`, holds `arr` so body lookups `arr[v]` omit tautological bounds checks. */
  readonly indicesOf?: QExpr;
}

export interface EnumerationOps {
  lower(e: TExpr, ctx: LowerContext): LoweredExpr;
  mentionsVar(e: TExpr, v: string): boolean;
  resolveTy?(ty: Ty | undefined): Ty | undefined;
  inferExprTy?(e: TExpr): Ty | undefined;
  /** When `false`, skip Stage 2 domain-refinement optimizations (default `true`). */
  readonly optimizeDomains?: boolean;
  readonly binders: BinderFactory;
}

// ── Pure syntactic matchers ─────────────────────────────────

export function splitAnd(e: TExpr): TExpr[] {
  return e.kind === "binop" && e.op === "&&"
    ? [...splitAnd(e.left as TExpr), ...splitAnd(e.right as TExpr)]
    : [e];
}

function splitOr(e: TExpr): TExpr[] {
  return e.kind === "binop" && e.op === "||"
    ? [...splitOr(e.left as TExpr), ...splitOr(e.right as TExpr)]
    : [e];
}

const isVarNamed = (e: TExpr, v: string): boolean => e.kind === "var" && e.name === v;

/** Match a symmetric pair such as v === E or v + E, in either order. */
function otherOperand(v: string, a: TExpr, b: TExpr, ops: EnumerationOps): TExpr | null {
  if (isVarNamed(a, v) && !ops.mentionsVar(b, v)) return b;
  if (isVarNamed(b, v) && !ops.mentionsVar(a, v)) return a;
  return null;
}

interface Bound {
  readonly side: "lo" | "hi";
  readonly value: TExpr;
  readonly strict: boolean;
  readonly offset?: TExpr;
}

// Orient every comparison as a < b or a <= b.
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

function matchPoint(c: TExpr, v: string, ops: EnumerationOps): TExpr | null {
  return c.kind === "binop" && (c.op === "===" || c.op === "==")
    ? otherOperand(v, c.left as TExpr, c.right as TExpr, ops)
    : null;
}

/** Both v in C and C.has(v) / C.includes(v) produce the same domain. */
function matchMembership(c: TExpr, v: string, ops: EnumerationOps, typeOf: (e: TExpr) => Ty | undefined) {
  if (c.kind === "binop" && c.op === "in" && isVarNamed(c.left as TExpr, v)) {
    const obj = c.right as TExpr;
    if (ops.mentionsVar(obj, v)) return null;
    const kind = typeOf(obj)?.kind;
    return kind === "set" || kind === "map" || kind === "array" ? { obj, kind } as const : null;
  }
  if (c.kind !== "call") return null;
  const fn = c.fn as TExpr;
  const args = c.args as TExpr[];
  if (fn.kind !== "field" || args.length !== 1 || !isVarNamed(args[0], v)) return null;
  const obj = fn.obj as TExpr;
  if (ops.mentionsVar(obj, v)) return null;
  const kind = typeOf(obj)?.kind;
  if (c.builtinId === "set.has" || (kind === "set" && fn.field === "has")) return { obj, kind: "set" as const };
  if (c.builtinId === "map.has" || (kind === "map" && fn.field === "has")) return { obj, kind: "map" as const };
  if (c.builtinId === "array.includes" || (kind === "array" && fn.field === "includes")) return { obj, kind: "array" as const };
  return null;
}

const I64_MAX = (1n << 63n) - 1n;

function staticIntValue(e: TExpr): bigint | null {
  if (e.kind === "num" && typeof e.value === "number" && Number.isSafeInteger(e.value)) return BigInt(e.value);
  if (e.kind === "bigint" && (typeof e.value === "string" || typeof e.value === "bigint" || typeof e.value === "number")) {
    try { return BigInt(e.value); } catch { return null; }
  }
  if (e.kind === "unop" && e.op === "-") {
    const inner = staticIntValue(e.expr as TExpr);
    return inner !== null ? -inner : null;
  }
  return null;
}

/** Pure value expressions with no integer arithmetic that could overflow Rust i64. */
function isOverflowFreeExpr(e: TExpr): boolean {
  switch (e.kind) {
    case "var": case "bool": case "str": return true;
    case "num": case "bigint": case "unop": {
      if (e.kind === "unop" && e.op !== "-") return false;
      const v = staticIntValue(e);
      return v !== null && v >= -I64_MAX && v <= I64_MAX;
    }
    case "field": return isOverflowFreeExpr(e.obj as TExpr);
    case "arrayLiteral": return (e.elems as TExpr[]).every(isOverflowFreeExpr);
    case "record":
      return (!e.spread || isOverflowFreeExpr(e.spread as TExpr)) &&
        (e.fields as { value: TExpr }[]).every(f => isOverflowFreeExpr(f.value));
    default: return false;
  }
}

function arrayLengthOwner(e: TExpr, typeOf: (e: TExpr) => Ty | undefined): TExpr | null {
  return e.kind === "field" && e.field === "length" && typeOf(e.obj as TExpr)?.kind === "array"
    ? (e.obj as TExpr) : null;
}

/**
 * Prefix factoring law (DESIGN_DEFINEDNESS.md):
 * - Leading `v`-free conjuncts move to `prefix` unconditionally.
 * - Later `v`-free conjuncts move to `prefix` only if both they and every
 *   unfactored conjunct crossed so far are syntactically total.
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
    if (!mentionsVar(c, v) && (rest.length === 0 || (restAllTotal && isTotalExpr(c, resolveTy, inferExprTy)))) {
      prefixExprs.push(c);
      continue;
    }
    rest.push(c);
    if (!isTotalExpr(c, resolveTy, inferExprTy)) restAllTotal = false;
  }
  return { prefixExprs, rest };
}

// ── Intermediate plan representation (AST-level, zero lowering) ─

interface PlanEnv {
  readonly v: string;
  readonly ty: Ty;
  readonly mode: EnumerationMode;
  readonly ops: EnumerationOps;
  readonly typeOf: (e: TExpr) => Ty | undefined;
  readonly total: (e: TExpr) => boolean;
}

type PointGuard =
  | { readonly kind: "rangeNonEmpty"; readonly lo: Bound | null; readonly hi: Bound }
  | { readonly kind: "shiftedNat"; readonly hi: Bound };

interface RawRange {
  readonly kind: "range";
  readonly lo: Bound | null;
  readonly loIdx: number;
  readonly hi: Bound;
  readonly hiIdx: number;
}

type RawDomain =
  | { readonly kind: "empty"; readonly point: TExpr }
  | { readonly kind: "point"; readonly expr: TExpr; readonly srcIdx: number; readonly guard?: PointGuard }
  | { readonly kind: "membership"; readonly obj: TExpr; readonly collKind: "set" | "map" | "array"; readonly srcIdx: number }
  | RawRange
  | { readonly kind: "union"; readonly branches: readonly RawPlan[]; readonly srcIdx: number };

interface RawPlan {
  readonly prefix: readonly TExpr[];
  /** Number of leading `v`-free conjuncts in `prefix` that appeared before `rest[0]`. */
  readonly leadingPrefixLen: number;
  readonly rest: readonly TExpr[];
  readonly domain: RawDomain;
  readonly residual: readonly TExpr[];
  /** True iff this plan is top-level (not inside a disjunction) and has no factored prefix. */
  readonly initial: boolean;
}

const isZeroLo = (lo: Bound | null, ty: Ty): boolean =>
  lo ? staticIntValue(lo.value) === 0n && !lo.strict : ty.kind === "nat";

const isIndicesHi = (hi: Bound, env: PlanEnv): TExpr | null =>
  hi.strict && !hi.offset ? arrayLengthOwner(hi.value, env.typeOf) : null;

const rangeIndicesOwner = (d: RawRange, env: PlanEnv): TExpr | null =>
  isZeroLo(d.lo, env.ty) ? isIndicesHi(d.hi, env) : null;

/** True iff emitting this domain produces a syntactically total set expression. */
function isRawDomainTotal(d: RawDomain, env: PlanEnv): boolean {
  switch (d.kind) {
    case "empty": case "union": return true; // accepted unions are total (or guard every partial branch)
    case "point": return env.total(d.expr);
    case "membership": return env.total(d.obj);
    case "range": return (!d.lo || env.total(d.lo.value)) && env.total(d.hi.value) && (!d.hi.offset || env.total(d.hi.offset));
  }
}

/** True iff evaluating this domain requires no speculative Rust i64 arithmetic. */
function isRawDomainOverflowFree(d: RawDomain, env: PlanEnv): boolean {
  switch (d.kind) {
    case "empty": return true;
    case "point": return !d.guard && isOverflowFreeExpr(d.expr);
    case "membership": return isOverflowFreeExpr(d.obj);
    case "range": { const owner = rangeIndicesOwner(d, env); return !!owner && isOverflowFreeExpr(owner); }
    case "union":
      return d.branches.every(b =>
        isRawDomainOverflowFree(b.domain, env) &&
        (env.mode === "result" ? isRawDomainTotal(b.domain, env) : b.prefix.length === 0));
  }
}

// Exactness discharges only this disjunction. Keep every sibling in source order.
function unionCover(rest: readonly TExpr[], srcIdx: number, branches: readonly RawPlan[], env: PlanEnv): Pick<RawPlan, "domain" | "residual"> {
  const exact = branches.every(bp =>
    bp.residual.length === 0 && (env.mode === "quantifier" || !isRawDomainTotal(bp.domain, env) || bp.prefix.length === 0));
  return {
    domain: { kind: "union", branches, srcIdx },
    residual: exact ? rest.filter((_, i) => i !== srcIdx) : rest,
  };
}

// ── Stage 1: Reference translation (first safe cover) ───────

function translateConjunction(conjuncts: readonly TExpr[], env: PlanEnv, topLevel: boolean): RawPlan | null {
  const { prefixExprs, rest } = factorPrefix(
    env.v, conjuncts, env.ops.mentionsVar, env.ops.resolveTy, env.ops.inferExprTy);
  const cover = extractFirstCover(rest, env);
  if (!cover) return null;
  let leadingPrefixLen = 0;
  while (leadingPrefixLen < conjuncts.length && !env.ops.mentionsVar(conjuncts[leadingPrefixLen], env.v)) {
    leadingPrefixLen++;
  }
  return { prefix: prefixExprs, leadingPrefixLen, rest, ...cover, initial: topLevel && prefixExprs.length === 0 };
}

function extractFirstCover(rest: readonly TExpr[], env: PlanEnv): { domain: RawDomain; residual: readonly TExpr[] } | null {
  const { v, ty, mode, ops, typeOf, total } = env;
  // A partial expression may cross only a single total, satisfiable
  // one-sided bound. An upper bound alone may exclude every natural.
  const canHoistPartial = (idx: number): boolean => {
    if (idx === 0) return true;
    if (idx !== 1) return false;
    const first = matchBound(rest[0], v, ops);
    return !!first && !first.offset && (first.side === "lo" || ty.kind !== "nat") && total(first.value);
  };

  let lo: Bound | null = null, hi: Bound | null = null;
  let loIdx = -1, hiIdx = -1, partialBound = false;

  for (let idx = 0; idx < rest.length; idx++) {
    const c = rest[idx];
    // Obligation 2: a quantifier must account for every earlier partial
    // conjunct. An already selected endpoint may only pair with its bound.
    if (mode === "quantifier" && idx > 0 && !total(rest[idx - 1])) {
      if (idx - 1 !== loIdx && idx - 1 !== hiIdx) break;
      partialBound = true;
    }

    const bound = matchBound(c, v, ops);
    if (bound) {
      if (bound.side === "lo" ? lo : hi) continue;
      if ((!total(bound.value) || (bound.offset && !total(bound.offset))) && !canHoistPartial(idx)) continue;
      if (bound.side === "lo") { lo = bound; loIdx = idx; } else { hi = bound; hiIdx = idx; }
      if (hi && (lo || ty.kind === "nat")) {
        return { domain: { kind: "range", lo, loIdx, hi, hiIdx }, residual: rest.filter((_, i) => i !== loIdx && i !== hiIdx) };
      }
      continue;
    }

    if (partialBound) continue;
    const residual = () => rest.filter((_, i) => i !== idx);

    if (c.kind === "binop" && c.op === "||") {
      const union = translateDisjunction(rest, idx, env);
      if (union) return { domain: union.domain, residual: union.residual };
      continue;
    }

    const point = matchPoint(c, v, ops);
    if (point && (total(point) || canHoistPartial(idx))) {
      return { domain: { kind: "point", expr: point, srcIdx: idx }, residual: residual() };
    }

    const member = matchMembership(c, v, ops, typeOf);
    if (member && (total(member.obj) || canHoistPartial(idx))) {
      return { domain: { kind: "membership", obj: member.obj, collKind: member.kind, srcIdx: idx }, residual: residual() };
    }
  }
  return null;
}

function translateDisjunction(rest: readonly TExpr[], idx: number, env: PlanEnv): RawPlan | null {
  const parts = splitOr(rest[idx]);
  if (parts.length < 2) return null;
  const branches: RawPlan[] = [];
  for (const part of parts) {
    const bp = translateConjunction(splitAnd(part), env, false);
    if (!bp) return null;
    const domTotal = isRawDomainTotal(bp.domain, env);
    if (env.mode === "quantifier" ? (!domTotal || !bp.prefix.every(env.total)) : (!domTotal && bp.prefix.length === 0)) {
      return null;
    }
    branches.push(bp);
  }
  return { prefix: [], leadingPrefixLen: 0, rest, ...unionCover(rest, idx, branches, env), initial: false };
}

// ── Stage 2: Domain optimization (cheaper equivalent domain) ─

function checkStaticRangeNonEmpty(lo: Bound | null, hi: Bound, ty: Ty): boolean | null {
  const lStatic = lo ? staticIntValue(lo.value) : 0n;
  const rStatic = staticIntValue(hi.value);
  if (lStatic === null || rStatic === null) return null;
  let minX = lo?.strict ? lStatic + 1n : lStatic;
  if (ty.kind === "nat" && minX < 0n) minX = 0n;
  const maxX = hi.strict ? rStatic - 1n : rStatic;
  return minX <= maxX;
}

/**
 * Pure `RawPlan -> RawPlan` optimization pass.
 *
 * Replaces an already-correct finite `range` with a cheaper equivalent domain
 * only when the range's own bounds are the sole preceding conjuncts in `rest`
 * and have total endpoints. Original bounds remain as residual filters when
 * the domain changes shape, preserving definedness and Rust i64 safety.
 */
function optimizePlan(plan: RawPlan, env: PlanEnv): RawPlan {
  if (plan.domain.kind === "union") {
    const branches = plan.domain.branches.map(b => optimizePlan(b, env));
    return { ...plan, ...unionCover(plan.rest, plan.domain.srcIdx, branches, env) };
  }
  if (plan.domain.kind !== "range") return plan;

  let cur = plan;
  let range = plan.domain;
  const coversLeading = range.lo
    ? (range.loIdx === 0 && range.hiIdx === 1) || (range.loIdx === 1 && range.hiIdx === 0)
    : range.hiIdx === 0;
  if (!coversLeading || !isRawDomainTotal(range, env)) return plan;
  if (range.hi.offset && env.ty.kind !== "nat") return plan;

  // O1: Narrow upper-only nat range with adjacent overflow-free lower bound (`r <= n && n <= r` -> `n.to(n)`).
  if (!range.lo && env.ty.kind === "nat" && !rangeIndicesOwner(range, env) && plan.rest.length > 1) {
    const b1 = matchBound(plan.rest[1], env.v, env.ops);
    if (b1 && b1.side === "lo" && env.total(b1.value) && isOverflowFreeExpr(b1.value)) {
      range = { kind: "range", lo: b1, loIdx: 1, hi: range.hi, hiIdx: range.hiIdx };
      cur = { ...plan, domain: range, residual: plan.rest.filter((_, i) => i !== range.loIdx && i !== range.hiIdx) };
    }
  }

  const nextIdx = range.lo ? 2 : 1;
  if (nextIdx >= cur.rest.length) return cur;
  const next = cur.rest[nextIdx];
  const hasIndices = !!rangeIndicesOwner(range, env);
  const replaceNext = (domain: RawDomain, residual: readonly TExpr[] = cur.rest.filter((_, i) => i !== nextIdx)): RawPlan =>
    ({ ...cur, domain, residual });

  // O2: Upgrade unshifted numeric cap on `[0, ...]` to adjacent `v < arr.length` (`arr.indices()`).
  const nextBound = matchBound(next, env.v, env.ops);
  if (nextBound) {
    const owner = nextBound.side === "hi" ? isIndicesHi(nextBound, env) : null;
    if (owner && !range.hi.offset && !hasIndices && isZeroLo(range.lo, env.ty) && env.total(nextBound.value) && isOverflowFreeExpr(owner)) {
      const upgraded: RawRange = { kind: "range", lo: range.lo, loIdx: range.loIdx, hi: nextBound, hiIdx: nextIdx };
      return replaceNext(upgraded, cur.rest.filter((_, i) => i !== upgraded.loIdx && i !== upgraded.hiIdx));
    }
    return cur;
  }

  // O3: Replace range with adjacent point equality `v === E`.
  const point = matchPoint(next, env.v, env.ops);
  if (point) {
    const overflowFree = isOverflowFreeExpr(point);
    const pointTotal = env.total(point);
    if (range.hi.offset) {
      if (!pointTotal || !overflowFree) return cur;
      const guard: PointGuard | undefined = staticIntValue(point) !== 0n ? { kind: "shiftedNat", hi: range.hi } : undefined;
      return replaceNext({ kind: "point", expr: point, srcIdx: nextIdx, guard });
    }
    if (!pointTotal && !(env.mode === "result" && cur.initial)) return cur;
    if (!overflowFree) {
      if (!cur.initial) return cur;
      const nonEmpty = checkStaticRangeNonEmpty(range.lo, range.hi, env.ty);
      if (nonEmpty === false) return replaceNext({ kind: "empty", point });
      const guard: PointGuard | undefined = nonEmpty === true ? undefined : { kind: "rangeNonEmpty", lo: range.lo, hi: range.hi };
      return replaceNext({ kind: "point", expr: point, srcIdx: nextIdx, guard });
    }
    return replaceNext({ kind: "point", expr: point, srcIdx: nextIdx });
  }

  // Remaining replacements only apply to unshifted, non-indices ranges.
  if (range.hi.offset || hasIndices) return cur;

  // O4: Replace numeric cap with adjacent total, overflow-free union.
  if (next.kind === "binop" && next.op === "||") {
    const rawUnion = translateDisjunction(cur.rest, nextIdx, env);
    if (!rawUnion) return cur;
    const optUnion = optimizePlan(rawUnion, env);
    if (!isRawDomainOverflowFree(optUnion.domain, env) || !isRawDomainTotal(optUnion.domain, env)) return cur;
    return replaceNext(optUnion.domain, optUnion.residual);
  }

  // O5: Replace numeric cap with adjacent overflow-free collection membership.
  const member = matchMembership(next, env.v, env.ops, env.typeOf);
  if (member && env.total(member.obj) && isOverflowFreeExpr(member.obj)) {
    return replaceNext({ kind: "membership", obj: member.obj, collKind: member.kind, srcIdx: nextIdx });
  }
  return cur;
}

// ── Stage 3: Emission (single lowering pass to Quint IR) ────

function lowerPrefixSeq(prefixExprs: readonly TExpr[], ctx: LowerContext, ops: EnumerationOps) {
  const lowered: LoweredExpr[] = [];
  let curCtx = ctx;
  for (const pe of prefixExprs) {
    const l = ops.lower(pe, curCtx);
    lowered.push(l);
    curCtx = withControlDep(curCtx, l.untrusted);
  }
  return { lowered, afterCtx: curCtx };
}

const isLength = (e: QExpr): boolean => e.kind === "method" && e.method === "length" && e.args.length === 0;
const isSimpleQExpr = (e: QExpr): boolean =>
  e.kind === "var" || e.kind === "global" || e.kind === "int" || e.kind === "bool" || e.kind === "str";

function buildRangeNonEmpty(l: LoweredExpr, loStrict: boolean, r: LoweredExpr, hiStrict: boolean, binders: BinderFactory): LoweredExpr {
  if (!loStrict && !hiStrict) return loweredEager(qBinop("<=", l.expr, r.expr), [l, r]);
  if (!loStrict || !hiStrict) return loweredEager(qBinop("<", l.expr, r.expr), [l, r]);
  // Both strict: l < x < r is nonempty iff l < r and l + 1 < r (overflow-safe).
  if (isSimpleQExpr(l.expr) && isSimpleQExpr(r.expr)) {
    return loweredEager(qBinop("and", qBinop("<", l.expr, r.expr), qBinop("<", qBinop("+", l.expr, qInt("1")), r.expr)), [l, r]);
  }
  const lb = binders.create("_lo"), rb = binders.create("_hi");
  const cond = qBinop("and", qBinop("<", qVar(lb), qVar(rb)), qBinop("<", qBinop("+", qVar(lb), qInt("1")), qVar(rb)));
  return loweredEager(qBlock([{ binder: lb, value: l.expr }, { binder: rb, value: r.expr }], cond, 4), [l, r]);
}

// Test raw endpoints before +/- 1 on strict bounds so empty ranges never overflow.
function buildUnshiftedRange(l: QExpr, loStrict: boolean, r: QExpr, hiStrict: boolean): QExpr {
  const lo = loStrict ? qBinop("+", l, qInt("1")) : l;
  const hi = hiStrict ? qBinop("-", r, qInt("1")) : r;
  const range = qMethod(lo, "to", [hi]);
  return loStrict || (hiStrict && !isLength(r)) ? qIf(qBinop("<", l, r), range, qCallGlobal("Set", [])) : range;
}

function buildShiftedRange(lo: QExpr, loStrict: boolean, hi: QExpr, offset: QExpr, hiStrict: boolean, binders: BinderFactory): QExpr {
  // A nonnegative inclusive endpoint cannot underflow on subtraction.
  if (!hiStrict && isLength(hi)) return buildUnshiftedRange(lo, loStrict, qBinop("-", hi, offset), false);
  const inputs = [
    { binder: binders.create("_lo"), value: lo },
    { binder: binders.create("_hi"), value: hi },
    { binder: binders.create("_off"), value: offset },
  ];
  const [l, r, k] = inputs.map(({ binder }) => qVar(binder));
  const zero = qInt("0");
  // With k < 0, fold strictness into k before subtracting.
  const adjusted = hiStrict ? qBinop("+", k, qInt("1")) : k;
  const negative = buildUnshiftedRange(l, loStrict, qBinop("-", r, adjusted), false);
  // With k >= 0, r - k cannot underflow for r >= 0; for r < 0 require l < 0 and k <= r - l.
  const safe = qBinop("or", qBinop(">=", r, zero), qBinop("and", qBinop("<", l, zero), qBinop("<=", k, qBinop("-", r, l))));
  const nonnegative = buildUnshiftedRange(l, loStrict, qBinop("-", r, k), hiStrict);
  return qBlock(inputs, qIf(qBinop("<", k, zero), negative, qIf(safe, nonnegative, qCallGlobal("Set", []))), 6);
}

function needsFullPrefix(plan: RawPlan, env: PlanEnv, total: boolean): boolean {
  return env.mode === "quantifier" ? plan.residual.length === 0 : !total;
}

/** True iff constructing this domain evaluates no speculative Rust i64 arithmetic. */
function isDomainConstructionOverflowFree(d: RawDomain, env: PlanEnv): boolean {
  switch (d.kind) {
    case "empty": return true;
    case "point": return !d.guard && isOverflowFreeExpr(d.expr);
    case "membership": return isOverflowFreeExpr(d.obj);
    case "range":
      return !d.hi.offset &&
        (!d.lo || isOverflowFreeExpr(d.lo.value)) &&
        isOverflowFreeExpr(d.hi.value);
    case "union":
      // Once a child is safe to construct, only a required prefix can add
      // work. Calling prefixToGuard here would traverse the child twice.
      return d.branches.every(b =>
        isDomainConstructionOverflowFree(b.domain, env) &&
        (!b.prefix.length || !needsFullPrefix(b, env, isRawDomainTotal(b.domain, env))));
  }
}

// A later branch may never run. Only speculate simple tests whose operands
// need no arithmetic. FULL_WF_CTX checks bounds on speculative result reads.
function safeGuard(e: TExpr): boolean {
  if (e.kind === "binop" &&
      ["===", "!==", "==", "!=", "<", "<=", ">", ">=", "&&", "||", "==>", "<==>"].includes(String(e.op))) {
    return safeGuard(e.left as TExpr) && safeGuard(e.right as TExpr);
  }
  if (e.kind === "unop" && e.op === "!") return safeGuard(e.expr as TExpr);
  if (e.kind === "index") return safeGuard(e.obj as TExpr) && safeGuard(e.idx as TExpr);
  return isOverflowFreeExpr(e);
}

function prefixToGuard(plan: RawPlan, env: PlanEnv, emittedTotal: boolean, atStart = false): readonly TExpr[] {
  if (!plan.prefix.length || needsFullPrefix(plan, env, emittedTotal)) return plan.prefix;
  if (!plan.leadingPrefixLen || isDomainConstructionOverflowFree(plan.domain, env)) return [];
  // Preserve short-circuit order. Leave the first unsafe test and everything
  // after it in the original predicate. The initial result prefix is unconditional.
  let count = 0;
  while (count < plan.leadingPrefixLen && (atStart || safeGuard(plan.prefix[count]))) count++;
  return plan.prefix.slice(0, count);
}

function emitPlan(plan: RawPlan, ctx: LowerContext, env: PlanEnv, atStart = true): DomainPlan {
  if (env.mode === "result") {
    // Under FULL_WF_CTX, controlDep is already true, so only lower the prefix
    // slice actually needed to guard a partial or non-overflow-free domain.
    // A leading prefix on a total domain at the start of `_ensures` stays under
    // TRUSTED_CTX so it matches `_ensures` without leaking `model_*` parameters.
    const emitted = emitDomain(plan.domain, plan.initial, ctx, env, atStart);
    const guardPrefix = prefixToGuard(plan, env, emitted.domain.isTotal, atStart);
    const prefixCtx = !emitted.domain.isTotal || !atStart ? ctx : TRUSTED_CTX;
    const prefix = guardPrefix.length > 0 ? lowerPrefixSeq(guardPrefix, prefixCtx, env.ops).lowered : [];
    return { prefix, ...emitted, residual: plan.residual };
  }
  const { lowered: prefix, afterCtx } = lowerPrefixSeq(plan.prefix, ctx, env.ops);
  return { prefix, ...emitDomain(plan.domain, plan.initial, afterCtx, env, false), residual: plan.residual };
}

function emitDomain(domain: RawDomain, initial: boolean, ctx: LowerContext, env: PlanEnv, atStart = false): Omit<DomainPlan, "prefix" | "residual"> {
  const { ops, ty, mode, typeOf } = env;
  const lower = (e: TExpr) => ops.lower(e, ctx);
  // In top-level `_valid` with empty prefix, a non-disjunction source at idx 0
  // is evaluated unconditionally in `_ensures` clause 0 (`controlDep: false`),
  // so lower it under TRUSTED_CTX rather than masking precondition violations.
  const lowerAt = (e: TExpr, idx: number) => ops.lower(e, mode === "result" && initial && idx === 0 ? TRUSTED_CTX : ctx);

  switch (domain.kind) {
    case "empty":
      // The quantifier consumed this equality. Still validate its source even
      // when no point will be evaluated. Result domains have _ensures for that.
      if (mode === "quantifier") lower(domain.point);
      return { domain: loweredAtom(qCallGlobal("Set", [])), nonNegativeGuaranteed: false };

    case "point": {
      const value = lowerAt(domain.expr, domain.srcIdx);
      let lowered = loweredEager(qCallGlobal("Set", [value.expr]), [value]);
      if (domain.guard?.kind === "rangeNonEmpty") {
        const { lo, hi } = domain.guard;
        const l = lo ? lower(lo.value) : loweredAtom(qInt("0"));
        const r = lower(hi.value);
        let cond = buildRangeNonEmpty(l, lo?.strict ?? false, r, hi.strict, ops.binders);
        const lStatic = lo ? staticIntValue(lo.value) : 0n;
        if (ty.kind === "nat" && lo && (lStatic === null || lStatic < 0n)) {
          cond = chainLoweredAnd([buildRangeNonEmpty(loweredAtom(qInt("0")), false, r, hi.strict, ops.binders), cond]);
        }
        lowered = loweredGuardedSet(cond, lowered);
      } else if (domain.guard?.kind === "shiftedNat") {
        const { hi } = domain.guard;
        const k = lower(hi.offset!), n = lower(hi.value);
        const within = qBinop(hi.strict ? "<" : "<=", value.expr, qBinop("-", n.expr, k.expr));
        const safe = qBinop("or", qBinop("<", k.expr, qInt("0")), qBinop("and", qBinop(">=", n.expr, qInt("0")), within));
        lowered = loweredGuardedSet(loweredEager(safe, [k, n, value]), lowered);
      }
      return { domain: lowered, nonNegativeGuaranteed: false };
    }

    case "membership": {
      const source = lowerAt(domain.obj, domain.srcIdx);
      let lowered = source;
      if (domain.collKind === "map") {
        lowered = loweredEager(qMethod(source.expr, "keys", []), [source]);
      } else if (domain.collKind === "array") {
        const acc = ops.binders.create("_s"), el = ops.binders.create("_el");
        const insert = qMethod(qVar(acc), "union", [qCallGlobal("Set", [qVar(el)])]);
        lowered = loweredEager(qMethod(source.expr, "foldl", [qCallGlobal("Set", []), qLambda([acc, el], insert)]), [source]);
      }
      return { domain: lowered, nonNegativeGuaranteed: false };
    }

    case "range": {
      const { lo, loIdx, hi, hiIdx } = domain;
      const l = lo ? lowerAt(lo.value, loIdx) : loweredAtom(qInt("0"));
      const loStrict = lo?.strict ?? false;
      const zero = l.expr.kind === "int" && l.expr.value === "0";
      const arrOwner = zero && !loStrict && hi.strict && !hi.offset ? arrayLengthOwner(hi.value, typeOf) : null;
      if (arrOwner) {
        const arr = lowerAt(arrOwner, hiIdx);
        return { domain: loweredEager(qMethod(arr.expr, "indices", []), [l, arr]), nonNegativeGuaranteed: true, indicesOf: arr.expr };
      }
      const r = lowerAt(hi.value, hiIdx);
      const k = hi.offset ? lowerAt(hi.offset, hiIdx) : null;
      const range = k
        ? buildShiftedRange(l.expr, loStrict, r.expr, k.expr, hi.strict, ops.binders)
        : buildUnshiftedRange(l.expr, loStrict, r.expr, hi.strict);
      return { domain: loweredEager(range, k ? [l, r, k] : [l, r]), nonNegativeGuaranteed: zero };
    }

    case "union": {
      const branchDomains: LoweredExpr[] = [];
      let allNonNeg = true;
      for (let i = 0; i < domain.branches.length; i++) {
        const branch = domain.branches[i];
        const bp = emitPlan(branch, ctx, env, atStart && domain.srcIdx === 0 && i === 0);
        if (mode === "quantifier") {
          const guardCount = prefixToGuard(branch, env, bp.domain.isTotal).length;
          branchDomains.push(guardCount > 0
            ? loweredGuardedSet(chainLoweredAnd(bp.prefix.slice(0, guardCount)), bp.domain) : bp.domain);
        } else {
          branchDomains.push(bp.domain.isTotal && bp.prefix.length === 0
            ? bp.domain : loweredGuardedValidSet(bp.prefix, bp.domain));
        }
        if (!bp.nonNegativeGuaranteed) allNonNeg = false;
      }
      let acc = branchDomains[0];
      for (let i = 1; i < branchDomains.length; i++) {
        const next = branchDomains[i];
        acc = { expr: qMethod(acc.expr, "union", [next.expr]), wf: combineAnd([acc.wf, next.wf]), isTotal: acc.isTotal && next.isTotal, untrusted: acc.untrusted || next.untrusted };
      }
      return { domain: acc, nonNegativeGuaranteed: allNonNeg };
    }
  }
}

// ── Public entry points ─────────────────────────────────────

function makePlanEnv(v: string, vTy: Ty, mode: EnumerationMode, ops: EnumerationOps): PlanEnv {
  return {
    v,
    ty: ops.resolveTy?.(vTy) ?? vTy,
    mode,
    ops,
    typeOf: ops.inferExprTy ?? ((e: TExpr) => ops.resolveTy?.(e.ty) ?? e.ty),
    total: (e: TExpr) => isTotalExpr(e, ops.resolveTy, ops.inferExprTy),
  };
}

function finalizePlan(raw: RawPlan | null, ctx: LowerContext, env: PlanEnv): DomainPlan | null {
  if (!raw) return null;
  const plan = env.ops.optimizeDomains === false ? raw : optimizePlan(raw, env);
  return emitPlan(plan, ctx, env);
}

/** Plan finite-domain enumeration for quantifier `guard` (Obligation 2). */
export function planQuantifierDomain(v: string, vTy: Ty, guard: TExpr, ctx: LowerContext, ops: EnumerationOps): DomainPlan | null {
  const env = makePlanEnv(v, vTy, "quantifier", ops);
  const raw = guard.kind === "binop" && guard.op === "||"
    ? translateDisjunction([guard], 0, env)
    : translateConjunction(splitAnd(guard), env, true);
  return finalizePlan(raw, ctx, env);
}

/**
 * Plan finite-domain enumeration for ordered `//@ ensures` clauses (`_valid`,
 * Obligation 1). Preceded/conditional partial domains are guarded under full
 * definedness; unconditional first-clause domains stay unguarded to match `_ensures`.
 */
export function planResultDomain(returnTy: Ty, ensures: readonly TExpr[], ops: EnumerationOps): LoweredExpr | null {
  const resolvedRetTy = (ops.resolveTy ? ops.resolveTy(returnTy) : returnTy) ?? returnTy;
  if (resolvedRetTy.kind === "bool") {
    return { expr: qCallGlobal("Set", [{ kind: "bool", value: true }, { kind: "bool", value: false }]), wf: null, isTotal: true, untrusted: false };
  }
  if ((resolvedRetTy.kind !== "int" && resolvedRetTy.kind !== "nat") || ensures.length === 0) return null;

  const env = makePlanEnv("\\result", resolvedRetTy, "result", ops);
  const plan = finalizePlan(translateConjunction(ensures.flatMap(splitAnd), env, true), FULL_WF_CTX, env);
  if (!plan) return null;
  return plan.domain.isTotal && plan.prefix.length === 0
    ? plan.domain
    : loweredGuardedValidSet(plan.prefix, plan.domain);
}
