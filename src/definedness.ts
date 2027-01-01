/**
 * Definedness algebra for LemmaScript -> Quint contract emission.
 *
 * Pairs every lowered Quint expression with its ordered McCarthy well-formedness
 * predicate, syntactic totality flag, and untrusted-binder dependence flag so
 * lowering and definedness guarding happen in a single pass.
 *
 * See DESIGN_DEFINEDNESS.md for the specification and counterexamples.
 */

import {
  qBinop,
  qBlock,
  qBool,
  qCallGlobal,
  qExprEqual,
  qExprKey,
  qField,
  qIf,
  qIndex,
  qInt,
  qJoin,
  qLambda,
  qMethod,
  qParen,
  qUnop,
  qVar,
  unwrapQParen,
  type BinderFactory,
  type QExpr,
} from "./quint-ir.js";
import type { TExpr, Ty, TypeDeclInfo, VariantInfo } from "./typed-info.js";

/** Result of lowering a LemmaScript `TExpr` once with its definedness metadata. */
export interface LoweredExpr {
  /** Lowered Quint IR value expression. */
  readonly expr: QExpr;
  /** Ordered well-formedness guard for untrusted / control-dependent partial ops. */
  readonly wf: QExpr | null;
  /** True iff the source expression contains NO partial operations anywhere (even input-only). */
  readonly isTotal: boolean;
  /** True iff the source expression depends on any binder in `ctx.untrusted`. */
  readonly untrusted: boolean;
}

/** Immutable context tracking untrusted binders, control dependence, and `.indices()` bounds. */
export interface LowerContext {
  readonly untrusted: ReadonlySet<string>;
  readonly controlDep: boolean;
  /** Quantifier binder IDs ranging directly over `arr.indices()`, mapped to `arr`. */
  readonly knownInBounds?: ReadonlyMap<number, QExpr>;
}

export const TRUSTED_CTX: LowerContext = {
  untrusted: new Set(),
  controlDep: false,
};

export const FULL_WF_CTX: LowerContext = {
  untrusted: new Set(),
  controlDep: true,
};

export function untrustedCtx(names: Iterable<string>, controlDep = false): LowerContext {
  return { untrusted: new Set(names), controlDep };
}

export function withControlDep(ctx: LowerContext, extraControlDep: boolean): LowerContext {
  if (!extraControlDep || ctx.controlDep) return ctx;
  return {
    untrusted: ctx.untrusted,
    controlDep: true,
    ...(ctx.knownInBounds ? { knownInBounds: ctx.knownInBounds } : {}),
  };
}

export function isKnownInBounds(ctx: LowerContext, idxExpr: QExpr, arrExpr: QExpr): boolean {
  if (!ctx.knownInBounds || ctx.knownInBounds.size === 0) return false;
  const idx = unwrapQParen(idxExpr);
  if (idx.kind !== "var") return false;
  const boundArr = ctx.knownInBounds.get(idx.binder.id);
  return Boolean(boundArr && qExprEqual(boundArr, arrExpr));
}

/** Flatten top-level `and` conjunctions in exact left-to-right evaluation order. */
export function flattenAnd(expr: QExpr): QExpr[] {
  const e = unwrapQParen(expr);
  if (e.kind === "binop" && e.op === "and") {
    return [...flattenAnd(e.left), ...flattenAnd(e.right)];
  }
  if (e.kind === "join" && e.op.trim() === "and") {
    return e.parts.flatMap(flattenAnd);
  }
  return [e];
}

function wrapForAndAtom(atom: QExpr): QExpr {
  if ((atom.kind === "binop" || atom.kind === "if" || atom.kind === "join") && atom.parens === false) {
    return qParen(atom);
  }
  return atom;
}

function addAndKeys(expr: QExpr, out: Set<string>): void {
  const stack: QExpr[] = [expr];
  while (stack.length > 0) {
    const e = unwrapQParen(stack.pop()!);
    if (e.kind === "binop" && e.op === "and") {
      stack.push(e.right, e.left);
    } else if (e.kind === "join" && e.op.trim() === "and") {
      for (let i = e.parts.length - 1; i >= 0; i--) stack.push(e.parts[i]);
    } else {
      out.add(qExprKey(e));
    }
  }
}

function simplifyGuardedAtomKeys(atom: QExpr, knownKeys: ReadonlySet<string>): QExpr | null {
  if (atom.kind === "binop" && (atom.op === "implies" || atom.op === "or")) {
    let rightKnown = knownKeys;
    if (atom.op === "implies") {
      const next = new Set(knownKeys);
      addAndKeys(atom.left, next);
      rightKnown = next;
    }
    const remRight = subtractWfByKeys(atom.right, rightKnown);
    if (!remRight) return null;
    if (remRight === atom.right) return atom;
    return qBinop(atom.op, atom.left, remRight, atom.parens);
  }
  if (atom.kind === "if") {
    const thenKnown = new Set(knownKeys);
    addAndKeys(atom.cond, thenKnown);
    const remThen = subtractWfByKeys(atom.then, thenKnown);
    const remElse = subtractWfByKeys(atom.else, knownKeys);
    if (!remThen && !remElse) return null;
    if (remThen && remElse && qExprEqual(remThen, remElse)) return remThen;
    if (remThen === atom.then && remElse === atom.else) return atom;
    return qIf(atom.cond, remThen ?? qBool(true), remElse ?? qBool(true), atom.parens);
  }
  return atom;
}

function subtractWfByKeys(
  target: QExpr | null | undefined,
  establishedKeys: ReadonlySet<string>,
): QExpr | null {
  if (!target) return null;
  const kept: QExpr[] = [];
  const known = new Set(establishedKeys);
  for (const atom of flattenAnd(target)) {
    if (atom.kind === "bool" && atom.value) continue;
    const atomKey = qExprKey(atom);
    if (known.has(atomKey)) continue;
    const simplified = simplifyGuardedAtomKeys(atom, known);
    if (!simplified) continue;
    const simpKey = qExprKey(simplified);
    if (!known.has(simpKey)) {
      kept.push(simplified);
      known.add(simpKey);
    }
  }
  if (kept.length === 0) return null;
  if (kept.length === 1) return kept[0];
  return qJoin(" and ", kept.map(wrapForAndAtom), true);
}

/**
 * Remove guard conjuncts from `target` that are already unconditionally checked
 * in `established` (pure tautological simplification: `G and (A implies G) <=> G`,
 * `G and (A or G) <=> G`, `G and (if (c) G else G) <=> G`), preserving exact
 * left-to-right McCarthy definedness.
 */
export function subtractWf(
  target: QExpr | null | undefined,
  established: readonly QExpr[],
): QExpr | null {
  if (!target) return null;
  const keys = new Set<string>();
  for (const e of established) addAndKeys(e, keys);
  return subtractWfByKeys(target, keys);
}

export function combineAnd(parts: readonly (QExpr | null | undefined)[]): QExpr | null {
  const unique: QExpr[] = [];
  const seen = new Set<string>();
  for (const p of parts) {
    if (!p) continue;
    for (const atom of flattenAnd(p)) {
      if (atom.kind === "bool" && atom.value) continue;
      const k = qExprKey(atom);
      if (!seen.has(k)) {
        seen.add(k);
        unique.push(atom);
      }
    }
  }
  if (unique.length === 0) return null;
  if (unique.length === 1) return unique[0];
  return qJoin(" and ", unique.map(wrapForAndAtom), true);
}

export function loweredAtom(expr: QExpr, untrusted = false): LoweredExpr {
  return { expr, wf: null, isTotal: true, untrusted };
}

export function loweredEager(
  expr: QExpr,
  children: readonly LoweredExpr[],
  extraWf: QExpr | null = null,
  opIsTotal = true,
): LoweredExpr {
  return {
    expr,
    wf: combineAnd([...children.map(c => c.wf), extraWf]),
    isTotal: opIsTotal && children.every(c => c.isTotal),
    untrusted: children.some(c => c.untrusted),
  };
}

export function loweredShortCircuitBinop(
  op: "&&" | "||" | "==>",
  left: LoweredExpr,
  right: LoweredExpr,
  expr: QExpr,
): LoweredExpr {
  if (!right.wf) {
    return {
      expr,
      wf: left.wf,
      isTotal: left.isTotal && right.isTotal,
      untrusted: left.untrusted || right.untrusted,
    };
  }
  const rightKeys = new Set<string>();
  if (left.wf) addAndKeys(left.wf, rightKeys);
  if (op !== "||") addAndKeys(left.expr, rightKeys);
  const remRightWf = subtractWfByKeys(right.wf, rightKeys);
  if (!remRightWf) {
    return {
      expr,
      wf: left.wf,
      isTotal: left.isTotal && right.isTotal,
      untrusted: left.untrusted || right.untrusted,
    };
  }
  const rightGuard = qBinop(op === "||" ? "or" : "implies", left.expr, remRightWf);
  return {
    expr,
    wf: left.wf ? combineAnd([left.wf, rightGuard]) : rightGuard,
    isTotal: left.isTotal && right.isTotal,
    untrusted: left.untrusted || right.untrusted,
  };
}

export function loweredConditional(
  cond: LoweredExpr,
  thenL: LoweredExpr,
  elseL: LoweredExpr,
  expr: QExpr,
): LoweredExpr {
  if (!thenL.wf && !elseL.wf) {
    return {
      expr,
      wf: cond.wf,
      isTotal: cond.isTotal && thenL.isTotal && elseL.isTotal,
      untrusted: cond.untrusted || thenL.untrusted || elseL.untrusted,
    };
  }
  const elseKeys = new Set<string>();
  if (cond.wf) addAndKeys(cond.wf, elseKeys);
  const thenKeys = new Set(elseKeys);
  addAndKeys(cond.expr, thenKeys);
  const remThenWf = subtractWfByKeys(thenL.wf, thenKeys);
  const remElseWf = subtractWfByKeys(elseL.wf, elseKeys);
  let branchWf: QExpr | null = null;
  if (remThenWf && remElseWf && qExprEqual(remThenWf, remElseWf)) {
    branchWf = remThenWf;
  } else if (remThenWf || remElseWf) {
    branchWf = qIf(cond.expr, remThenWf ?? qBool(true), remElseWf ?? qBool(true));
  }
  return {
    expr,
    wf: branchWf ? (cond.wf ? combineAnd([cond.wf, branchWf]) : branchWf) : cond.wf,
    isTotal: cond.isTotal && thenL.isTotal && elseL.isTotal,
    untrusted: cond.untrusted || thenL.untrusted || elseL.untrusted,
  };
}

/** Combine a non-empty sequence of already-lowered prefix conjuncts left-to-right. */
export function chainLoweredAnd(parts: readonly LoweredExpr[]): LoweredExpr {
  if (parts.length === 0) {
    throw new Error("chainLoweredAnd requires at least one part");
  }
  let acc = parts[0];
  for (let i = 1; i < parts.length; i++) {
    const next = parts[i];
    acc = loweredShortCircuitBinop("&&", acc, next, qBinop("and", acc.expr, next.expr));
  }
  return acc;
}

/**
 * Guard a lowered set expression `dom` under a lowered quantifier prefix `prefix`
 * as `if (prefix) dom else Set()`. Preserves `wf` as `prefix.wf and (prefix implies dom.wf)`.
 */
export function loweredGuardedSet(prefix: LoweredExpr, dom: LoweredExpr): LoweredExpr {
  if (!dom.wf) {
    return {
      expr: qIf(prefix.expr, dom.expr, qCallGlobal("Set", [])),
      wf: prefix.wf,
      isTotal: prefix.isTotal && dom.isTotal,
      untrusted: prefix.untrusted || dom.untrusted,
    };
  }
  const domKeys = new Set<string>();
  if (prefix.wf) addAndKeys(prefix.wf, domKeys);
  addAndKeys(prefix.expr, domKeys);
  const remDomWf = subtractWfByKeys(dom.wf, domKeys);
  return {
    expr: qIf(prefix.expr, dom.expr, qCallGlobal("Set", [])),
    wf: remDomWf
      ? combineAnd([prefix.wf, qBinop("implies", prefix.expr, remDomWf)])
      : prefix.wf,
    isTotal: prefix.isTotal && dom.isTotal,
    untrusted: prefix.untrusted || dom.untrusted,
  };
}

/**
 * Guard a speculative `_valid` partial domain `dom` (lowered under `FULL_WF_CTX`)
 * with its optional lowered prefix `prefix` as `if (wf(P) and P and wf(D)) D else Set()`.
 * Treating an empty `prefix` as `true` yields `if (wf(D)) D else Set()`.
 */
export function loweredGuardedValidSet(
  prefix: readonly LoweredExpr[],
  dom: LoweredExpr,
): LoweredExpr {
  const pChain = prefix.length > 0 ? chainLoweredAnd(prefix) : null;
  const guard = combineAnd([pChain?.wf, pChain?.expr, dom.wf]);
  if (!guard) return dom;
  return {
    expr: qIf(guard, dom.expr, qCallGlobal("Set", [])),
    wf: null,
    isTotal: true,
    untrusted: Boolean(pChain?.untrusted) || dom.untrusted,
  };
}

/**
 * Pure syntactic totality check: returns true iff `e` contains NO partial
 * operations anywhere (even input-only ones). Used by Enumeration before
 * deciding whether a conjunct may be crossed or hoisted.
 */
export function isTotalExpr(
  e: TExpr,
  resolveTy?: (ty: Ty | undefined) => Ty | undefined,
  inferExprTy?: (expr: TExpr) => Ty | undefined,
): boolean {
  const exprTy = (expr: TExpr): Ty | undefined =>
    inferExprTy ? inferExprTy(expr) : resolveTy ? resolveTy(expr.ty) : expr.ty;
  switch (e.kind) {
    case "var":
    case "num":
    case "bigint":
    case "bool":
    case "str":
      return true;
    case "unop":
      return isTotalExpr(e.expr as TExpr, resolveTy, inferExprTy);
    case "binop":
      return (
        e.op !== "/" &&
        e.op !== "%" &&
        isTotalExpr(e.left as TExpr, resolveTy, inferExprTy) &&
        isTotalExpr(e.right as TExpr, resolveTy, inferExprTy)
      );
    case "field":
      return isTotalExpr(e.obj as TExpr, resolveTy, inferExprTy);
    case "conditional":
      return (
        isTotalExpr(e.cond as TExpr, resolveTy, inferExprTy) &&
        isTotalExpr(e.then as TExpr, resolveTy, inferExprTy) &&
        isTotalExpr(e.else as TExpr, resolveTy, inferExprTy)
      );
    case "arrayLiteral":
      return (e.elems as TExpr[]).every(el => isTotalExpr(el, resolveTy, inferExprTy));
    case "record":
      return (
        (e.spread ? isTotalExpr(e.spread as TExpr, resolveTy, inferExprTy) : true) &&
        (e.fields as { name: string; value: TExpr }[]).every(f => isTotalExpr(f.value, resolveTy, inferExprTy))
      );
    case "call": {
      const bid = (e as { builtinId?: string }).builtinId;
      const fnE = e.fn as TExpr;
      const rawArgs = e.args as TExpr[];
      if (fnE.kind === "field") {
        const obj = fnE.obj as TExpr;
        const objTy = exprTy(obj);
        const method = fnE.field as string;
        if (
          ((bid === "set.has" || (objTy?.kind === "set" && method === "has")) && rawArgs.length === 1) ||
          ((bid === "map.has" || (objTy?.kind === "map" && method === "has")) && rawArgs.length === 1) ||
          ((bid === "map.keys" || (objTy?.kind === "map" && method === "keys")) && rawArgs.length === 0) ||
          ((bid === "array.includes" || (objTy?.kind === "array" && method === "includes")) && rawArgs.length === 1)
        ) {
          return isTotalExpr(obj, resolveTy, inferExprTy) && rawArgs.every(a => isTotalExpr(a, resolveTy, inferExprTy));
        }
      }
      return false;
    }
    default:
      return false;
  }
}

export interface NatGuardUnionInfo {
  readonly decl: TypeDeclInfo;
  readonly variantByName: ReadonlyMap<string, VariantInfo>;
  readonly fieldOwners: ReadonlyMap<string, { variant: VariantInfo; ctor: string; ty: Ty }[]>;
}

/**
 * Emit the implicit non-negativity guard required for a value `expr` to inhabit
 * a LemmaScript type `ty` containing `nat` (directly or inside records, tuples,
 * unions, arrays, sets, or maps). Returns `null` when `ty` contains no `nat`.
 */
export function natGuardForExpr(
  expr: QExpr,
  ty: Ty | undefined,
  ctx: {
    binders: BinderFactory;
    records: ReadonlyMap<string, TypeDeclInfo>;
    aliases: ReadonlyMap<string, Ty>;
    unions: ReadonlyMap<string, NatGuardUnionInfo>;
    sanitizeIdent: (s: string) => string;
  },
  seen = new Set<string>(),
): QExpr | null {
  if (!ty) return null;
  switch (ty.kind) {
    case "nat": {
      if (expr.kind === "int") {
        try {
          if (BigInt(expr.value) >= 0n) return null;
        } catch {
          // fall through to explicit guard
        }
      }
      return qBinop("<=", qInt("0"), expr);
    }
    case "array": {
      const idxB = ctx.binders.create("_i");
      const elemGuard = natGuardForExpr(qIndex(expr, qVar(idxB)), ty.elem, ctx, seen);
      if (!elemGuard) return null;
      return qMethod(qMethod(expr, "indices", []), "forall", [qLambda([idxB], elemGuard)]);
    }
    case "set": {
      const elB = ctx.binders.create("_el");
      const elemGuard = natGuardForExpr(qVar(elB), ty.elem, ctx, seen);
      if (!elemGuard) return null;
      return qMethod(expr, "forall", [qLambda([elB], elemGuard)]);
    }
    case "map": {
      const kB = ctx.binders.create("_k");
      const kGuard = natGuardForExpr(qVar(kB), ty.key, ctx, seen);
      const vGuard = natGuardForExpr(qMethod(expr, "get", [qVar(kB)]), ty.value, ctx, seen);
      const combined = combineAnd([kGuard, vGuard]);
      if (!combined) return null;
      return qMethod(qMethod(expr, "keys", []), "forall", [qLambda([kB], combined)]);
    }
    case "tuple": {
      const parts = ty.elems.map((elemTy, idx) =>
        natGuardForExpr(qField(expr, `_${idx + 1}`), elemTy, ctx, seen),
      );
      return combineAnd(parts);
    }
    case "user": {
      if (seen.has(ty.name)) return null;
      const nextSeen = new Set(seen);
      nextSeen.add(ty.name);
      const alias = ctx.aliases.get(ty.name);
      if (alias) return natGuardForExpr(expr, alias, ctx, nextSeen);
      const rec = ctx.records.get(ty.name);
      if (rec?.fields) {
        const parts = rec.fields.map(f =>
          natGuardForExpr(qField(expr, f.name), f.type, ctx, nextSeen),
        );
        return combineAnd(parts);
      }
      const union = ctx.unions.get(ty.name);
      if (union?.decl.variants) {
        const parts: (QExpr | null)[] = [];
        for (const variant of union.decl.variants) {
          const fieldGuards = variant.fields.map(f =>
            natGuardForExpr(
              qCallGlobal(`${union.decl.name}_${ctx.sanitizeIdent(f.name)}`, [expr]),
              f.type,
              ctx,
              nextSeen,
            ),
          );
          const vGuard = combineAnd(fieldGuards);
          if (vGuard) {
            const isTag = qCallGlobal(`${union.decl.name}_is_${ctx.sanitizeIdent(variant.name)}`, [expr]);
            parts.push(qBinop("implies", isTag, vGuard));
          }
        }
        return combineAnd(parts);
      }
      return null;
    }
    default:
      return null;
  }
}

/**
 * Construct the pure Quint truncating division helper matching LemmaScript's
 * `JSTruncDiv` / `Int.tdiv` across TypeScript, Rust, TLC, and Apalache.
 *
 * Uses non-positive magnitudes (`na <= 0`, `nb < 0`) so `i64::MIN` (`-2^63`)
 * never overflows negation in Quint's Rust simulator, while still passing only
 * strictly positive operands `(nb - na) / (-nb)` to native `/` so TLC and
 * Apalache agree on every representable signed input.
 */
export function buildTruncDivHelper(name: string, binders: BinderFactory): {
  name: string;
  params: [ReturnType<BinderFactory["create"]>, ReturnType<BinderFactory["create"]>];
  body: QExpr;
} {
  const aB = binders.create("a", { ty: "int" });
  const bB = binders.create("b", { ty: "int" });
  const naB = binders.create("na");
  const nbB = binders.create("nb");
  const q1B = binders.create("q1");
  const negA = qIf(qBinop(">", qVar(aB), qInt("0"), false), qUnop("-", qVar(aB)), qVar(aB), false);
  const negB = qIf(qBinop(">", qVar(bB), qInt("0"), false), qUnop("-", qVar(bB)), qVar(bB), false);
  const signDiff = qBinop(
    "!=",
    qBinop("<", qVar(aB), qInt("0")),
    qBinop("<", qVar(bB), qInt("0")),
    false,
  );
  const eqBranch = qIf(signDiff, qUnop("-", qInt("1")), qInt("1"));
  const gtBranch = qBlock(
    [
      {
        binder: q1B,
        value: qBinop("/", qBinop("-", qVar(nbB), qVar(naB)), qUnop("-", qVar(nbB)), false),
      },
    ],
    qIf(
      signDiff,
      qBinop("-", qUnop("-", qInt("1")), qVar(q1B)),
      qBinop("+", qInt("1"), qVar(q1B)),
      false,
    ),
    6,
  );
  const eqCond = qBinop(
    "and",
    qBinop("!=", qVar(nbB), qInt("0")),
    qBinop("==", qVar(naB), qVar(nbB)),
    false,
  );
  const body = qBlock(
    [
      { binder: naB, value: negA },
      { binder: nbB, value: negB },
    ],
    qIf(
      qBinop(">", qVar(naB), qVar(nbB), false),
      qInt("0"),
      qIf(eqCond, eqBranch, gtBranch, false),
      false,
    ),
    4,
  );
  return { name, params: [aB, bB], body };
}

/**
 * Construct the pure Quint truncating remainder helper matching LemmaScript's
 * `JSRem` / `Int.tmod` across TypeScript, Rust, TLC, and Apalache.
 *
 * Uses non-positive magnitudes (`na <= 0`, `nb < 0`) so `i64::MIN` (`-2^63`)
 * never overflows negation in Quint's Rust simulator, while passing only
 * strictly positive operands `(nb - na) % (-nb)` to native `%`.
 */
export function buildTruncModHelper(name: string, binders: BinderFactory): {
  name: string;
  params: [ReturnType<BinderFactory["create"]>, ReturnType<BinderFactory["create"]>];
  body: QExpr;
} {
  const aB = binders.create("a", { ty: "int" });
  const bB = binders.create("b", { ty: "int" });
  const naB = binders.create("na");
  const nbB = binders.create("nb");
  const rB = binders.create("r");
  const negA = qIf(qBinop(">", qVar(aB), qInt("0"), false), qUnop("-", qVar(aB)), qVar(aB), false);
  const negB = qIf(qBinop(">", qVar(bB), qInt("0"), false), qUnop("-", qVar(bB)), qVar(bB), false);
  const gtBranch = qBlock(
    [
      {
        binder: rB,
        value: qBinop("%", qBinop("-", qVar(nbB), qVar(naB)), qUnop("-", qVar(nbB)), false),
      },
    ],
    qIf(qBinop("<", qVar(aB), qInt("0"), false), qUnop("-", qVar(rB)), qVar(rB), false),
    6,
  );
  const eqCond = qBinop(
    "and",
    qBinop("!=", qVar(nbB), qInt("0")),
    qBinop("==", qVar(naB), qVar(nbB)),
    false,
  );
  const body = qBlock(
    [
      { binder: naB, value: negA },
      { binder: nbB, value: negB },
    ],
    qIf(
      qBinop(">", qVar(naB), qVar(nbB), false),
      qVar(aB),
      qIf(eqCond, qInt("0"), gtBranch, false),
      false,
    ),
    4,
  );
  return { name, params: [aB, bB], body };
}
