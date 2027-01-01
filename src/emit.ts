/**
 * Strict LemmaScript → Quint contract emitter.
 *
 * Consumes the Typed IR JSON produced by `lsc info --typed [--bodies]` and emits
 * a Quint module containing:
 *   - Type declarations (records, discriminated unions + tag/field helpers)
 *   - Pure non-recursive helpers lowered from definitional postconditions
 *     (`\result === E`) or verified structural list folds
 *   - Precondition predicates (`<fn>_requires`) from `//@ requires`
 *   - Postcondition relations (`<fn>_ensures`) from `//@ ensures`
 *   - Bounded nondeterministic contract oracles (`<fn>_valid`)
 *   - Explicit typed interpretation parameters (`model_<fn>`) for calls to
 *     abstract or unlowered pure functions
 *
 * See TRANSLATION.md for the plain-English specification of every lowering rule.
 */

import path from "node:path";
import {
  buildTruncDivHelper,
  buildTruncModHelper,
  chainLoweredAnd,
  combineAnd,
  flattenAnd,
  isKnownInBounds,
  loweredAtom,
  loweredConditional,
  loweredEager,
  loweredShortCircuitBinop,
  natGuardForExpr,
  subtractWf,
  TRUSTED_CTX,
  untrustedCtx,
  withControlDep,
  type LowerContext,
  type LoweredExpr,
} from "./definedness.js";
import {
  planQuantifierDomain,
  planResultDomain,
  splitAnd,
  type EnumerationOps,
} from "./enumeration.js";
import {
  BinderFactory,
  collectFreeGlobals,
  QUINT_RESERVED,
  qBinop,
  qBlock,
  qBool,
  qCallBinder,
  qCallExpr,
  qCallGlobal,
  qField,
  qGlobal,
  qIf,
  qIndex,
  qInt,
  qJoin,
  qLambda,
  qList,
  qMethod,
  qParen,
  qRecord,
  qStr,
  qTuple,
  qUnop,
  qVar,
  renderPureDef,
  sanitizeBinderHint,
  type Binder,
  type QExpr,
  type QLet,
} from "./quint-ir.js";
import type {
  TExpr,
  TParam,
  TStmt,
  Ty,
  TypeDeclInfo,
  TypedExternInfo,
  TypedFnInfo,
  TypedInfoOutput,
  VariantInfo,
} from "./typed-info.js";

export interface QuintDiagnostic {
  severity: "error" | "warning";
  fn?: string;
  section: "type" | "requires" | "ensures" | "helper" | "candidates";
  message: string;
}

export interface FrozenCandidateUniverse {
  /** Exact emitted `pure def/val <fn>_universe(...): Set[<Record>] = ...` block. */
  code: string;
  /** Direct local helper function names referenced by the frozen universe definition. */
  localDeps: string[];
  /** Return record type name, for validation/diagnostics. */
  recordName: string;
  /** Ordered interpretation parameter dependencies (`id` and rendered `name`) baked into `code`. */
  modelParams?: { id: string; name: string }[];
  /** True when the frozen universe body calls the truncating integer division helper. */
  usesTruncDiv?: boolean;
  /** True when the frozen universe body calls the truncating integer remainder helper. */
  usesTruncMod?: boolean;
}

export interface QuintEmitOptions {
  moduleName?: string;
  /** When true (default), `emitQuintFile` throws `QuintEmitError` on any error diagnostic. */
  strict?: boolean;
  /** Optional allowlist of function names to export (plus their local dependencies). */
  include?: string[];
  /** Optional list of flat-record function names to generate `<fn>_universe` and `<fn>_candidates` helpers for. */
  candidates?: string[];
}

export interface BooleanOracleExplainProbe {
  /** Target Boolean function name whose `<fn>_valid` oracle should be instrumented. */
  fnName: string;
  /** Original (unmutated) function info used to emit the baseline comparison oracle. */
  originalFn: TypedFnInfo;
  /** Unique per-probe tag token used in `q::debug` markers. */
  tagToken: string;
}

export interface InternalQuintEmitOptions extends QuintEmitOptions {
  /** Precomputed `<fn>_universe` definitions frozen from the original contract before mutation. */
  frozenUniverses?: Map<string, FrozenCandidateUniverse>;
  /** Optional probe instrumentation comparing original vs mutated Boolean `_valid` answers. */
  explainProbe?: BooleanOracleExplainProbe;
}

export interface QuintEmitMetadata {
  candidateUniverses: Map<string, FrozenCandidateUniverse>;
  helperDefinitions: Map<string, string>;
  helperCalls: Map<string, string[]>;
}

export interface QuintEmitResult {
  code: string;
  moduleName: string;
  diagnostics: QuintDiagnostic[];
  emitted: {
    types: string[];
    helpers: string[];
    requires: string[];
    ensures: string[];
    oracles: string[];
    candidates?: string[];
    parameters: Record<string, string[]>;
  };
}

export class QuintEmitError extends Error {
  constructor(
    public readonly sourceName: string,
    public readonly diagnostics: QuintDiagnostic[],
  ) {
    const details = diagnostics
      .filter(d => d.severity === "error")
      .map(d => `  - ${d.fn ? `${d.fn} (${d.section})` : d.section}: ${d.message}`)
      .join("\n");
    super(`Quint contract emission failed for ${sourceName}:\n${details}`);
    this.name = "QuintEmitError";
  }
}

export type QuintInputModule = Pick<TypedInfoOutput, "typeDecls" | "functions"> & {
  file?: string;
  externs?: TypedExternInfo[];
};

interface CallableDecl {
  name: string;
  params: TParam[];
  returnTy: Ty;
  requires: TExpr[];
  ensures: TExpr[];
  isExtern: boolean;
  fn?: TypedFnInfo;
}

interface EmittedRef {
  fn: string;
  section: "requires" | "ensures" | "helper" | "candidates";
  callerKey: string;
  callee: string;
  targetKind: "fn" | "requires";
}

interface GuardSite {
  readonly fnName: string;
  readonly callerKey: string;
}

interface UnionMeta {
  decl: TypeDeclInfo;
  discriminant: string;
  ctorName: Map<string, string>;
  variantByName: Map<string, VariantInfo>;
  fieldOwners: Map<string, { variant: VariantInfo; ctor: string; ty: Ty }[]>;
}

const QUINT_BINOPS: Record<string, string> = {
  "===": "==",
  "==": "==",
  "!==": "!=",
  "!=": "!=",
  "<": "<",
  "<=": "<=",
  ">": ">",
  ">=": ">=",
  "+": "+",
  "-": "-",
  "*": "*",
  "/": "/",
  "%": "%",
  "&&": "and",
  "||": "or",
  "==>": "implies",
  "<==>": "iff",
};

function pascalCase(s: string): string {
  const cleaned = s.replace(/[^A-Za-z0-9_]/g, "_");
  if (!cleaned) return "V";
  return cleaned[0].toUpperCase() + cleaned.slice(1);
}

function sanitizeIdent(s: string): string {
  const cleaned = s.replace(/[^A-Za-z0-9_]/g, "_");
  if (!cleaned) return "_x";
  return /^[0-9]/.test(cleaned) ? `_${cleaned}` : cleaned;
}

function defaultExprForTy(
  ty: Ty,
  unions: Map<string, UnionMeta>,
  records: Map<string, TypeDeclInfo>,
  seen = new Set<string>(),
): string {
  switch (ty.kind) {
    case "bool": return "false";
    case "int":
    case "nat": return "0";
    case "string": return '""';
    case "array": return "[]";
    case "set": return "Set()";
    case "map": return "Map()";
    case "tuple": return `(${ty.elems.map(e => defaultExprForTy(e, unions, records, seen)).join(", ")})`;
    case "user": {
      if (seen.has(ty.name)) {
        throw new Error(`Recursive user type '${ty.name}' cannot synthesize a default Quint value`);
      }
      const nextSeen = new Set(seen);
      nextSeen.add(ty.name);
      const u = unions.get(ty.name);
      if (u && u.decl.variants && u.decl.variants.length > 0) {
        const v0 = u.decl.variants[0];
        const ctor = u.ctorName.get(v0.name)!;
        if (v0.fields.length === 0) return ctor;
        const fields = v0.fields
          .map(f => `${f.name}: ${defaultExprForTy(f.type ?? { kind: "int" }, unions, records, nextSeen)}`)
          .join(", ");
        return `${ctor}({ ${fields} })`;
      }
      const r = records.get(ty.name);
      if (r && r.fields) {
        const fields = r.fields
          .map(f => `${f.name}: ${defaultExprForTy(f.type ?? { kind: "int" }, unions, records, nextSeen)}`)
          .join(", ");
        return `{ ${fields} }`;
      }
      throw new Error(`Cannot synthesize default Quint value for user type '${ty.name}'`);
    }
    default:
      throw new Error(`Unsupported type '${ty.kind}' in Quint default expression`);
  }
}

function describeTy(ty: Ty | undefined): string {
  if (!ty) return "unknown";
  switch (ty.kind) {
    case "string":
      return ty.values && ty.values.length > 0 ? `string union (${ty.values.map(v => JSON.stringify(v)).join(" | ")})` : "string";
    case "user":
      return ty.name;
    case "array":
      return `${describeTy(ty.elem)}[]`;
    case "set":
      return `Set<${describeTy(ty.elem)}>`;
    case "map":
      return `Map<${describeTy(ty.key)}, ${describeTy(ty.value)}>`;
    case "tuple":
      return `[${ty.elems.map(describeTy).join(", ")}]`;
    default:
      return ty.kind;
  }
}

function isSupportedCandidateFieldTy(
  ty: Ty | undefined,
): ty is { kind: "bool" } | { kind: "int"; big?: boolean } | { kind: "nat"; big?: boolean } | { kind: "string" } {
  if (!ty) return false;
  if (ty.kind === "bool" || ty.kind === "int" || ty.kind === "nat") return true;
  if (ty.kind === "string") return !ty.values || ty.values.length === 0;
  return false;
}

class QuintEmitter {
  private unions = new Map<string, UnionMeta>();
  private records = new Map<string, TypeDeclInfo>();
  private aliases = new Map<string, Ty>();
  private localFns = new Map<string, TypedFnInfo>();
  private pureExterns = new Map<string, TypedExternInfo>();
  private callableDecls = new Map<string, CallableDecl>();
  private localFnNames = new Set<string>();
  private emittedPureFns = new Set<string>();
  private emittedTypes: string[] = [];
  private emittedRequires: string[] = [];
  private emittedEnsures: string[] = [];
  private emittedOracles: string[] = [];
  private emittedCandidates: string[] = [];
  private emittedSymbols: { name: string; kind: string }[] = [];
  private candidateUniverses = new Map<string, FrozenCandidateUniverse>();
  private helperDefinitions = new Map<string, string>();
  private helperCalls = new Map<string, Set<string>>();
  private diagnostics: QuintDiagnostic[] = [];
  private binders = new BinderFactory();
  private readonly typeNames = new Set<string>();
  private envStack: Map<string, Binder>[] = [];
  private activeModelBinders = new Map<string, Binder>();
  private needs = new Map<string, string[]>();
  private params = new Map<string, { name: string; ty: string; value: boolean }>();
  private availableRequires = new Set<string>();
  private foldCalls: Set<string> | null = null;
  private emittedRefs: EmittedRef[] = [];
  private truncDivName = "__lsq_truncDiv";
  private truncModName = "__lsq_truncMod";
  private usesTruncDiv = false;
  private usesTruncMod = false;

  constructor(
    private mod: QuintInputModule,
    private options: InternalQuintEmitOptions = {},
    private isScanPass = false,
  ) {
    for (const fn of mod.functions) {
      this.localFns.set(fn.name, fn);
      this.localFnNames.add(fn.name);
      this.callableDecls.set(fn.name, {
        name: fn.name,
        params: fn.params,
        returnTy: fn.returnTy,
        requires: fn.requires,
        ensures: fn.ensures,
        isExtern: false,
        fn,
      });
    }
    for (const ext of mod.externs ?? []) {
      if (
        ext.impure ||
        (ext.typeParams && ext.typeParams.length > 0) ||
        ext.returnTy.kind === "void" ||
        this.localFns.has(ext.flat) ||
        this.pureExterns.has(ext.flat)
      ) {
        continue;
      }
      this.pureExterns.set(ext.flat, ext);
      this.localFnNames.add(ext.flat);
      this.callableDecls.set(ext.flat, {
        name: ext.flat,
        params: ext.params,
        returnTy: ext.returnTy,
        requires: ext.requires,
        ensures: ext.ensures,
        isExtern: true,
      });
    }
    for (const td of mod.typeDecls) {
      this.typeNames.add(td.name);
      if (td.kind === "discriminated-union" && td.variants) {
        const ctorName = new Map<string, string>();
        const variantByName = new Map<string, VariantInfo>();
        const fieldOwners = new Map<string, { variant: VariantInfo; ctor: string; ty: Ty }[]>();
        const usedCtors = new Set<string>();
        for (const v of td.variants) {
          let c = pascalCase(v.name);
          if (usedCtors.has(c)) c = `${pascalCase(td.name)}_${c}`;
          usedCtors.add(c);
          ctorName.set(v.name, c);
          variantByName.set(v.name, v);
          for (const f of v.fields) {
            const list = fieldOwners.get(f.name) ?? [];
            list.push({ variant: v, ctor: c, ty: f.type ?? { kind: "int" } });
            fieldOwners.set(f.name, list);
          }
        }
        this.unions.set(td.name, {
          decl: td,
          discriminant: td.discriminant ?? "tag",
          ctorName,
          variantByName,
          fieldOwners,
        });
      } else if (td.kind === "record") {
        this.records.set(td.name, td);
      } else if (td.kind === "alias" && td.aliasOfTy) {
        this.aliases.set(td.name, td.aliasOfTy);
      }
    }
  }

  private lookupBinder(name: string): Binder | null {
    for (let i = this.envStack.length - 1; i >= 0; i--) {
      const hit = this.envStack[i].get(name);
      if (hit !== undefined) return hit;
    }
    return null;
  }

  private withScope<T>(bindings: Map<string, Binder> | Record<string, Binder>, fn: () => T): T {
    this.envStack.push(bindings instanceof Map ? new Map(bindings) : new Map(Object.entries(bindings)));
    try {
      return fn();
    } finally {
      this.envStack.pop();
    }
  }

  private withDefScope<T>(
    defKey: string,
    params: readonly TParam[],
    extraBinders: { sourceName: string; binder: Binder }[],
    fn: (ctx: {
      allBinders: Binder[];
      paramBinders: Binder[];
      modelBinders: Map<string, Binder>;
    }) => T,
  ): T {
    const modelBinders = new Map<string, Binder>();
    const allBinders: Binder[] = [];
    for (const id of this.needs.get(defKey) ?? []) {
      const mp = this.params.get(id)!;
      const mb = this.binders.create(mp.name, { ty: mp.ty });
      modelBinders.set(id, mb);
      allBinders.push(mb);
    }
    const paramBinders: Binder[] = [];
    const scope = new Map<string, Binder>();
    for (const p of params) {
      // Quint resolves parameter type annotations in the parameter scope.
      const pb = this.binders.create(p.name, { ty: this.emitTy(p.ty), avoid: this.typeNames });
      paramBinders.push(pb);
      allBinders.push(pb);
      scope.set(p.name, pb);
    }
    for (const extra of extraBinders) {
      allBinders.push(extra.binder);
      scope.set(extra.sourceName, extra.binder);
    }
    const prevModels = this.activeModelBinders;
    this.activeModelBinders = modelBinders;
    this.envStack.push(scope);
    try {
      return fn({ allBinders, paramBinders, modelBinders });
    } finally {
      this.envStack.pop();
      this.activeModelBinders = prevModels;
    }
  }

  private emitVar(name: string): QExpr {
    const local = this.lookupBinder(name);
    if (local) return qVar(local);
    const model = this.activeModelBinders.get(name);
    if (model) return qVar(model);
    return qGlobal(name);
  }

  private emitTy(ty: Ty): string {
    switch (ty.kind) {
      case "bool": return "bool";
      case "int":
      case "nat": return "int";
      case "string": return "str";
      case "array": return `List[${this.emitTy(ty.elem)}]`;
      case "set": return `Set[${this.emitTy(ty.elem)}]`;
      case "map": return `${this.emitTy(ty.key)} -> ${this.emitTy(ty.value)}`;
      case "tuple": return `(${ty.elems.map(e => this.emitTy(e)).join(", ")})`;
      case "user": return ty.name;
      case "real":
        throw new Error("Type 'real' is not supported in Quint contracts (Quint only supports exact integers)");
      default:
        throw new Error(`Type '${ty.kind}' is not supported in Quint contracts`);
    }
  }

  private emitTypeDecls(): string[] {
    const out: string[] = [];
    for (const td of this.mod.typeDecls) {
      try {
        if (td.kind === "record" && td.fields) {
          const lines: string[] = [`  type ${td.name} = {`];
          for (const f of td.fields) {
            lines.push(`    ${f.name}: ${this.emitTy(f.type ?? { kind: "int" })},`);
          }
          lines.push(`  }`);
          lines.push("");
          out.push(...lines);
          this.emittedTypes.push(td.name);
          this.emittedSymbols.push({ name: td.name, kind: "type" });
        } else if (td.kind === "discriminated-union" && td.variants) {
          const meta = this.unions.get(td.name)!;
          const lines: string[] = [`  type ${td.name} =`];
          for (const v of td.variants) {
            const ctor = meta.ctorName.get(v.name)!;
            this.emittedSymbols.push({ name: ctor, kind: "constructor" });
            if (v.fields.length === 0) {
              lines.push(`    | ${ctor}`);
            } else {
              const payload = v.fields
                .map(f => `${f.name}: ${this.emitTy(f.type ?? { kind: "int" })}`)
                .join(", ");
              lines.push(`    | ${ctor}({ ${payload} })`);
            }
          }
          lines.push("");
          for (const v of td.variants) {
            const ctor = meta.ctorName.get(v.name)!;
            const pat = v.fields.length === 0 ? ctor : `${ctor}(_)`;
            const isHelper = `${td.name}_is_${sanitizeIdent(v.name)}`;
            this.emittedSymbols.push({ name: isHelper, kind: "union helper" });
            lines.push(
              `  pure def ${isHelper}(x: ${td.name}): bool = match x { | ${pat} => true | _ => false }`,
            );
          }
          for (const [fname, owners] of meta.fieldOwners) {
            const fty = owners[0].ty;
            const arms = owners.map(o => `| ${o.ctor}(v) => v.${fname}`).join(" ");
            const needsWild = owners.length < td.variants.length;
            const wild = needsWild ? ` | _ => ${defaultExprForTy(fty, this.unions, this.records)}` : "";
            const fieldHelper = `${td.name}_${sanitizeIdent(fname)}`;
            this.emittedSymbols.push({ name: fieldHelper, kind: "union helper" });
            lines.push(
              `  pure def ${fieldHelper}(x: ${td.name}): ${this.emitTy(fty)} = match x { ${arms}${wild} }`,
            );
          }
          lines.push("");
          out.push(...lines);
          this.emittedTypes.push(td.name);
          this.emittedSymbols.push({ name: td.name, kind: "type" });
        } else if (td.kind === "string-union") {
          out.push(`  type ${td.name} = str`);
          out.push("");
          this.emittedTypes.push(td.name);
          this.emittedSymbols.push({ name: td.name, kind: "type" });
        } else if (td.kind === "alias" && td.aliasOfTy) {
          out.push(`  type ${td.name} = ${this.emitTy(td.aliasOfTy)}`);
          out.push("");
          this.emittedTypes.push(td.name);
          this.emittedSymbols.push({ name: td.name, kind: "type" });
        } else if (td.kind === "opaque") {
          out.push(`  type ${td.name} = int`);
          out.push("");
          this.emittedTypes.push(td.name);
          this.emittedSymbols.push({ name: td.name, kind: "type" });
        }
      } catch (err) {
        const msg = err instanceof Error ? err.message : String(err);
        this.diagnostics.push({ severity: "error", fn: td.name, section: "type", message: msg });
        out.push(`  // Note: type ${td.name} omitted (${msg})`);
        out.push("");
      }
    }
    return out;
  }

  private tryLowerDiscriminantTest(
    e: Extract<TExpr, { kind: "binop" }>,
    ctx: LowerContext,
    guardSite?: GuardSite,
  ): LoweredExpr | null {
    if (e.op !== "===" && e.op !== "==" && e.op !== "!==" && e.op !== "!=") return null;
    const check = (lhs: TExpr, rhs: TExpr): LoweredExpr | null => {
      if (lhs.kind === "field" && rhs.kind === "str") {
        const obj = lhs.obj as TExpr;
        const objTy = this.inferExprTy(obj);
        if (objTy?.kind === "user") {
          const meta = this.unions.get(objTy.name);
          if (meta && lhs.field === meta.discriminant && meta.variantByName.has(rhs.value as string)) {
            const objL = this.lowerExpr(obj, ctx, guardSite);
            const call = qCallGlobal(
              `${meta.decl.name}_is_${sanitizeIdent(rhs.value as string)}`,
              [objL.expr],
            );
            const expr = e.op === "===" || e.op === "==" ? call : qUnop("not", call);
            return loweredEager(expr, [objL]);
          }
        }
      }
      return null;
    };
    return check(e.left, e.right) ?? check(e.right, e.left);
  }

  private isVarNamed(e: TExpr, v: string): boolean {
    return e.kind === "var" && e.name === v;
  }

  private isNumLit(e: TExpr, val: number): boolean {
    return e.kind === "num" && e.value === val;
  }

  private isLengthZeroCheck(cond: TExpr, xsName: string): boolean {
    if (cond.kind !== "binop" || (cond.op !== "===" && cond.op !== "==")) return false;
    const isLen = (e: TExpr) => e.kind === "field" && e.field === "length" && this.isVarNamed(e.obj as TExpr, xsName);
    return (isLen(cond.left as TExpr) && this.isNumLit(cond.right as TExpr, 0))
      || (this.isNumLit(cond.left as TExpr, 0) && isLen(cond.right as TExpr));
  }

  private isVarZeroCheck(cond: TExpr, name: string): boolean {
    if (cond.kind !== "binop" || (cond.op !== "===" && cond.op !== "==")) return false;
    return (this.isVarNamed(cond.left as TExpr, name) && this.isNumLit(cond.right as TExpr, 0))
      || (this.isNumLit(cond.left as TExpr, 0) && this.isVarNamed(cond.right as TExpr, name));
  }

  private isSlice1(e: TExpr, xsName: string): boolean {
    return (
      e.kind === "call" &&
      (e.fn as TExpr).kind === "field" &&
      ((e.fn as Extract<TExpr, { kind: "field" }>).field === "slice") &&
      this.isVarNamed((e.fn as Extract<TExpr, { kind: "field" }>).obj, xsName) &&
      (e.args as TExpr[]).length === 1 &&
      this.isNumLit((e.args as TExpr[])[0], 1)
    );
  }

  private isSubNum(e: TExpr, varName: string, delta: number): boolean {
    return (
      e.kind === "binop" &&
      e.op === "-" &&
      this.isVarNamed(e.left as TExpr, varName) &&
      this.isNumLit(e.right as TExpr, delta)
    );
  }

  private matchesUnchangedParams(args: TExpr[], params: TParam[], fromIdx: number): boolean {
    if (args.length !== params.length) return false;
    for (let j = fromIdx; j < params.length; j++) {
      if (!this.isVarNamed(args[j], params[j].name)) return false;
    }
    return true;
  }

  private mentionsVar(e: TExpr, v: string): boolean {
    switch (e.kind) {
      case "var": return e.name === v;
      case "num": case "bigint": case "str": case "bool": case "havoc": return false;
      case "binop": return this.mentionsVar(e.left as TExpr, v) || this.mentionsVar(e.right as TExpr, v);
      case "unop": case "checkedUnwrap": return this.mentionsVar(e.expr as TExpr, v);
      case "index": return this.mentionsVar(e.obj as TExpr, v) || this.mentionsVar(e.idx as TExpr, v);
      case "field": return this.mentionsVar(e.obj as TExpr, v);
      case "call": return this.mentionsVar(e.fn as TExpr, v) || (e.args as TExpr[]).some(a => this.mentionsVar(a, v));
      case "conditional":
        return this.mentionsVar(e.cond as TExpr, v)
          || this.mentionsVar(e.then as TExpr, v)
          || this.mentionsVar(e.else as TExpr, v);
      case "arrayLiteral": return (e.elems as TExpr[]).some(x => this.mentionsVar(x, v));
      case "record":
        return (e.spread ? this.mentionsVar(e.spread as TExpr, v) : false)
          || (e.fields as { name: string; value: TExpr }[]).some(f => this.mentionsVar(f.value, v));
      case "forall": case "exists": return e.var !== v && this.mentionsVar(e.body as TExpr, v);
      default: return true;
    }
  }

  private collectLocalCalls(e: TExpr, out: Set<string>): void {
    this.visitExpr(e, node => {
      if (node.kind === "call") {
        const fnE = node.fn as TExpr;
        if (fnE.kind === "var" && this.localFnNames.has(fnE.name as string)) {
          out.add(fnE.name as string);
        }
      }
    });
  }

  private visitExpr(e: TExpr, visit: (node: TExpr) => void): void {
    visit(e);
    switch (e.kind) {
      case "binop":
        this.visitExpr(e.left as TExpr, visit);
        this.visitExpr(e.right as TExpr, visit);
        break;
      case "unop":
      case "checkedUnwrap":
        this.visitExpr(e.expr as TExpr, visit);
        break;
      case "index":
        this.visitExpr(e.obj as TExpr, visit);
        this.visitExpr(e.idx as TExpr, visit);
        break;
      case "field":
        this.visitExpr(e.obj as TExpr, visit);
        break;
      case "call":
        this.visitExpr(e.fn as TExpr, visit);
        for (const a of e.args as TExpr[]) this.visitExpr(a, visit);
        break;
      case "conditional":
        this.visitExpr(e.cond as TExpr, visit);
        this.visitExpr(e.then as TExpr, visit);
        this.visitExpr(e.else as TExpr, visit);
        break;
      case "arrayLiteral":
        for (const x of e.elems as TExpr[]) this.visitExpr(x, visit);
        break;
      case "record":
        if (e.spread) this.visitExpr(e.spread as TExpr, visit);
        for (const f of e.fields as { name: string; value: TExpr }[]) this.visitExpr(f.value, visit);
        break;
      case "forall":
      case "exists":
        this.visitExpr(e.body as TExpr, visit);
        break;
      default:
        break;
    }
  }

  private resultName(decl: CallableDecl, needsKey = `${decl.name}_ensures`): string {
    const used = new Set<string>([decl.name]);
    for (const p of decl.params) {
      used.add(p.name);
      used.add(sanitizeBinderHint(p.name));
    }
    for (const id of this.needs.get(needsKey) ?? []) {
      const mp = this.params.get(id);
      if (mp) used.add(mp.name);
    }
    for (const expr of [...decl.requires, ...decl.ensures]) {
      this.visitExpr(expr, node => {
        if (node.kind === "var") {
          const n = node.name as string;
          used.add(n);
          used.add(sanitizeBinderHint(n));
        } else if (node.kind === "forall" || node.kind === "exists") {
          const v = node.var as string;
          used.add(v);
          used.add(sanitizeBinderHint(v));
        }
      });
    }
    if (!used.has("res")) return "res";
    if (!used.has("_res")) return "_res";
    for (let i = 0; ; i++) {
      const cand = `_res${i}`;
      if (!used.has(cand)) return cand;
    }
  }

  private recordHelperMeta(fnName: string, definition: string, callees: Iterable<string>): void {
    this.helperDefinitions.set(fnName, definition);
    const set = this.helperCalls.get(fnName) ?? new Set<string>();
    for (const c of callees) {
      if (c !== fnName) set.add(c);
    }
    this.helperCalls.set(fnName, set);
  }

  private modelArgExprs(key: string, modelBinders = this.activeModelBinders): QExpr[] {
    return (this.needs.get(key) ?? []).map(id => {
      const mb = modelBinders.get(id);
      return mb ? qVar(mb) : qGlobal(this.params.get(id)!.name);
    });
  }

  private emitCall(name: string, args: QExpr[]): QExpr {
    const p = this.params.get(name);
    if (p) {
      const mb = this.activeModelBinders.get(name);
      if (mb) return p.value ? qVar(mb) : qCallBinder(mb, args);
      return p.value ? qGlobal(p.name) : qCallGlobal(p.name, args);
    }
    const allArgs = [...this.modelArgExprs(name), ...args];
    if (allArgs.length === 0 && this.callableDecls.has(name)) {
      return qGlobal(name);
    }
    return qCallGlobal(name, allArgs);
  }

  private recordLocalCalls(
    fn: string,
    section: "requires" | "ensures" | "helper" | "candidates",
    exprs: TExpr[],
    callerKeyOverride?: string,
  ): Set<string> {
    const calls = new Set<string>();
    for (const e of exprs) this.collectLocalCalls(e, calls);
    const callerKey = callerKeyOverride ?? (section === "helper" ? fn : `${fn}_${section}`);
    for (const callee of calls) {
      this.emittedRefs.push({ fn, section, callerKey, callee, targetKind: "fn" });
    }
    return calls;
  }

  private resolveTy(ty: Ty | undefined, seen = new Set<string>()): Ty | undefined {
    let cur = ty;
    while (cur && cur.kind === "user") {
      if (seen.has(cur.name)) break;
      const target = this.aliases.get(cur.name);
      if (!target) break;
      seen.add(cur.name);
      cur = target;
    }
    return cur;
  }

  /**
   * Resolve the type of a `TExpr`, structurally inferring through indexing,
   * field projections, map lookups, calls, conditionals, and unwraps when `lsc`
   * leaves nested alias-derived subexpressions typed as `unknown`.
   */
  private inferExprTy(e: TExpr): Ty | undefined {
    if (e.ty && e.ty.kind !== "unknown") {
      return this.resolveTy(e.ty);
    }
    switch (e.kind) {
      case "index": {
        const objTy = this.inferExprTy(e.obj as TExpr);
        if (objTy?.kind === "array") return this.resolveTy(objTy.elem);
        const idxExpr = e.idx as TExpr;
        if (
          objTy?.kind === "tuple" &&
          idxExpr.kind === "num" &&
          typeof idxExpr.value === "number" &&
          Number.isInteger(idxExpr.value)
        ) {
          return this.resolveTy(objTy.elems[idxExpr.value]);
        }
        return undefined;
      }
      case "field": {
        const objTy = this.inferExprTy(e.obj as TExpr);
        const field = e.field as string;
        if (field === "length" && objTy?.kind === "array") return { kind: "nat" };
        if (field === "size" && (objTy?.kind === "set" || objTy?.kind === "map")) return { kind: "nat" };
        if (objTy?.kind === "user") {
          const rec = this.records.get(objTy.name);
          const recField = rec?.fields?.find(f => f.name === field);
          if (recField?.type) return this.resolveTy(recField.type);
          const owners = this.unions.get(objTy.name)?.fieldOwners.get(field);
          if (owners && owners.length > 0) return this.resolveTy(owners[0].ty);
        }
        return undefined;
      }
      case "call": {
        const fnE = e.fn as TExpr;
        if (fnE.kind === "field") {
          const objTy = this.inferExprTy(fnE.obj as TExpr);
          const method = fnE.field as string;
          if (method === "get" && objTy?.kind === "map") return this.resolveTy(objTy.value);
          if (method === "keys" && objTy?.kind === "map") return { kind: "set", elem: objTy.key };
          if (
            (method === "has" && (objTy?.kind === "set" || objTy?.kind === "map")) ||
            (method === "includes" && objTy?.kind === "array")
          ) {
            return { kind: "bool" };
          }
        } else if (fnE.kind === "var") {
          const decl = this.callableDecls.get(String(fnE.name));
          if (decl) return this.resolveTy(decl.returnTy);
        }
        return undefined;
      }
      case "conditional":
        return this.inferExprTy(e.then as TExpr) ?? this.inferExprTy(e.else as TExpr);
      case "checkedUnwrap":
        return this.inferExprTy(e.expr as TExpr);
      case "arrayLiteral": {
        const elems = e.elems as TExpr[];
        if (elems.length > 0) {
          const elemTy = this.inferExprTy(elems[0]);
          if (elemTy) return { kind: "array", elem: elemTy };
        }
        return undefined;
      }
      default:
        return this.resolveTy(e.ty);
    }
  }

  private pruneUnusedRequiresRefs(
    refMark: number,
    usedExprs: readonly (QExpr | null | undefined)[],
  ): void {
    if (this.emittedRefs.length <= refMark) return;
    const nonNull = usedExprs.filter((e): e is QExpr => Boolean(e));
    const usedGlobals = collectFreeGlobals(nonNull);
    let write = refMark;
    for (let i = refMark; i < this.emittedRefs.length; i++) {
      const ref = this.emittedRefs[i];
      if (ref.targetKind !== "requires" || usedGlobals.has(`${ref.callee}_requires`)) {
        this.emittedRefs[write++] = ref;
      }
    }
    this.emittedRefs.length = write;
  }

  private enumerationOps(guardSite?: GuardSite): EnumerationOps {
    return {
      lower: (expr, ctx) => this.lowerExpr(expr, ctx, guardSite),
      mentionsVar: (expr, v) => this.mentionsVar(expr, v),
      resolveTy: ty => this.resolveTy(ty),
      inferExprTy: expr => this.inferExprTy(expr),
      binders: this.binders,
    };
  }

  private lowerQuantifier(
    kind: "forall" | "exists",
    v: string,
    body: TExpr,
    vTy: Ty,
    ctx: LowerContext,
    guardSite?: GuardSite,
  ): LoweredExpr {
    const resolvedVTy = this.resolveTy(vTy) ?? vTy;

    // Boolean quantifier binders enumerate `Set(true, false)` directly, preserving
    // exact short-circuit semantics even across disjunctions.
    if (resolvedVTy?.kind === "bool") {
      const qBinder = this.binders.create(v);
      const domExpr = qCallGlobal("Set", [qBool(true), qBool(false)]);
      const innerUntrusted = new Set(ctx.untrusted);
      innerUntrusted.delete(v);
      const innerCtx: LowerContext = {
        untrusted: innerUntrusted,
        controlDep: ctx.controlDep,
        ...(ctx.knownInBounds ? { knownInBounds: ctx.knownInBounds } : {}),
      };
      const bodyL = this.withScope({ [v]: qBinder }, () =>
        this.lowerExpr(body, innerCtx, guardSite),
      );
      const quantExpr = qMethod(domExpr, kind, [qLambda([qBinder], bodyL.expr)]);
      const quantWf = bodyL.wf ? qMethod(domExpr, "forall", [qLambda([qBinder], bodyL.wf)]) : null;
      return {
        expr: quantExpr,
        wf: quantWf,
        isTotal: false,
        untrusted: bodyL.untrusted,
      };
    }

    let guard: TExpr;
    let concl: TExpr | null = null;
    if (kind === "forall") {
      if (body.kind !== "binop" || body.op !== "==>") {
        throw new Error(`Cannot lower quantifier 'forall(${v}, ...)' to a safe finite Quint domain`);
      }
      guard = body.left as TExpr;
      concl = body.right as TExpr;
    } else {
      guard = body;
    }

    const refMark = this.emittedRefs.length;
    const plan = planQuantifierDomain(v, resolvedVTy, guard, ctx, this.enumerationOps(guardSite));
    if (!plan) {
      this.emittedRefs.length = refMark;
      throw new Error(`Cannot lower quantifier '${kind}(${v}, ...)' to a safe finite Quint domain`);
    }
    this.pruneUnusedRequiresRefs(refMark, [
      plan.domain.expr,
      plan.domain.wf,
      ...plan.prefix.flatMap(p => [p.expr, p.wf]),
    ]);

    let domExpr = plan.domain.expr;
    if (resolvedVTy?.kind === "nat") {
      if (!plan.nonNegativeGuaranteed) {
        const natB = this.binders.create("_nat");
        domExpr = qMethod(domExpr, "filter", [
          qLambda([natB], qBinop(">=", qVar(natB), qInt("0"), false)),
        ]);
      }
    } else {
      const natB = this.binders.create("_nat");
      const elemNatGuard = natGuardForExpr(qVar(natB), resolvedVTy, {
        binders: this.binders,
        records: this.records,
        aliases: this.aliases,
        unions: this.unions,
        sanitizeIdent,
      });
      if (elemNatGuard) {
        domExpr = qMethod(domExpr, "filter", [qLambda([natB], elemNatGuard)]);
      }
    }

    const domainControl = ctx.controlDep || plan.prefix.some(p => p.untrusted);
    const bodyControl = domainControl || plan.domain.untrusted;
    const qBinder = this.binders.create(v);

    const { bodyExpr, innerWf, bodyUntrusted } = this.withScope({ [v]: qBinder }, () => {
      const innerUntrusted = new Set(ctx.untrusted);
      if (plan.domain.untrusted) innerUntrusted.add(v);
      else innerUntrusted.delete(v);

      let innerKnownInBounds = ctx.knownInBounds;
      if (plan.indicesOf) {
        const nextMap = new Map(ctx.knownInBounds);
        nextMap.set(qBinder.id, plan.indicesOf);
        innerKnownInBounds = nextMap;
      }

      let curControlDep = bodyControl;
      const residualLowered: LoweredExpr[] = [];
      const seenResidualExprs: QExpr[] = [];
      const establishedWf: QExpr[] = [];
      const wfParts: (QExpr | null)[] = [];

      for (const rExpr of plan.residual) {
        const rL = this.lowerExpr(
          rExpr,
          {
            untrusted: innerUntrusted,
            controlDep: curControlDep,
            ...(innerKnownInBounds ? { knownInBounds: innerKnownInBounds } : {}),
          },
          guardSite,
        );
        residualLowered.push(rL);
        const rKnown =
          seenResidualExprs.length > 0
            ? [...establishedWf, ...seenResidualExprs.flatMap(flattenAnd)]
            : establishedWf;
        const remWf = subtractWf(rL.wf, rKnown);
        if (remWf) {
          if (seenResidualExprs.length > 0) {
            wfParts.push(qBinop("implies", qJoin(" and ", seenResidualExprs, true), remWf));
          } else {
            wfParts.push(remWf);
            establishedWf.push(...flattenAnd(remWf));
          }
        }
        seenResidualExprs.push(rL.expr);
        if (rL.untrusted) {
          innerUntrusted.add(v);
          curControlDep = true;
        }
      }

      if (kind === "forall") {
        const conclL = this.lowerExpr(
          concl!,
          {
            untrusted: innerUntrusted,
            controlDep: curControlDep,
            ...(innerKnownInBounds ? { knownInBounds: innerKnownInBounds } : {}),
          },
          guardSite,
        );
        const conclKnown =
          seenResidualExprs.length > 0
            ? [...establishedWf, ...seenResidualExprs.flatMap(flattenAnd)]
            : establishedWf;
        const remConclWf = subtractWf(conclL.wf, conclKnown);
        if (remConclWf) {
          wfParts.push(
            seenResidualExprs.length > 0
              ? qBinop("implies", qJoin(" and ", seenResidualExprs, true), remConclWf)
              : remConclWf,
          );
        }
        const rhs =
          residualLowered.length === 0
            ? conclL.expr
            : qBinop(
                "implies",
                qJoin(" and ", residualLowered.map(r => qParen(r.expr)), true),
                qParen(conclL.expr),
              );
        return {
          bodyExpr: rhs,
          innerWf: combineAnd(wfParts),
          bodyUntrusted: residualLowered.some(r => r.untrusted) || conclL.untrusted,
        };
      }

      const pred =
        residualLowered.length === 0
          ? qBool(true)
          : qJoin(" and ", residualLowered.map(r => qParen(r.expr)), false);
      return {
        bodyExpr: pred,
        innerWf: combineAnd(wfParts),
        bodyUntrusted: residualLowered.some(r => r.untrusted),
      };
    });

    const quantWf = innerWf ? qMethod(domExpr, "forall", [qLambda([qBinder], innerWf)]) : null;
    const quantLowered: LoweredExpr = {
      expr: qMethod(domExpr, kind, [qLambda([qBinder], bodyExpr)]),
      wf: combineAnd([plan.domain.wf, quantWf]),
      isTotal: false,
      untrusted: plan.domain.untrusted || bodyUntrusted,
    };

    if (plan.prefix.length === 0) return quantLowered;
    const prefixChain = chainLoweredAnd(plan.prefix);
    if (kind === "forall") {
      return loweredShortCircuitBinop(
        "==>",
        prefixChain,
        quantLowered,
        qBinop("implies", prefixChain.expr, quantLowered.expr),
      );
    }
    return loweredShortCircuitBinop(
      "&&",
      prefixChain,
      quantLowered,
      qBinop("and", prefixChain.expr, quantLowered.expr),
    );
  }

  private lowerExpr(e: TExpr, ctx: LowerContext, guardSite?: GuardSite): LoweredExpr {
    if (this.inferExprTy(e)?.kind === "real") {
      throw new Error("Real-valued expression is not supported in Quint contracts (Quint only supports exact integers)");
    }
    switch (e.kind) {
      case "var": {
        const name = e.name as string;
        return loweredAtom(this.emitVar(name), ctx.untrusted.has(name));
      }
      case "num":
        if (!Number.isInteger(e.value)) {
          throw new Error(`Non-integer numeric literal '${e.value}' is not supported in Quint contracts`);
        }
        return loweredAtom(qInt(String(e.value)));
      case "bigint":
        return loweredAtom(qInt(String(e.value)));
      case "bool":
        return loweredAtom(qBool(Boolean(e.value)));
      case "str":
        return loweredAtom(qStr(String(e.value)));
      case "unop": {
        const inner = this.lowerExpr(e.expr as TExpr, ctx, guardSite);
        if (e.op === "!") return loweredEager(qUnop("not", inner.expr), [inner]);
        if (e.op === "-") return loweredEager(qUnop("-", inner.expr), [inner]);
        if (e.op === "+") return inner;
        throw new Error(`Unsupported unary operator '${e.op}' in Quint contract emitter`);
      }
      case "binop": {
        const disc = this.tryLowerDiscriminantTest(
          e as Extract<TExpr, { kind: "binop" }>,
          ctx,
          guardSite,
        );
        if (disc !== null) return disc;
        const opRaw = e.op as string;
        if (opRaw === "in") {
          const left = this.lowerExpr(e.left as TExpr, ctx, guardSite);
          const rightExpr = e.right as TExpr;
          const right = this.lowerExpr(rightExpr, ctx, guardSite);
          const rightTy = this.inferExprTy(rightExpr);
          if (rightTy?.kind === "set") {
            return loweredEager(qMethod(left.expr, "in", [right.expr]), [left, right]);
          }
          if (rightTy?.kind === "map") {
            return loweredEager(qMethod(left.expr, "in", [qMethod(right.expr, "keys", [])]), [left, right]);
          }
          if (rightTy?.kind === "array") {
            const idxB = this.binders.create("_idx");
            return loweredEager(
              qMethod(qMethod(right.expr, "indices", []), "exists", [
                qLambda([idxB], qBinop("==", qIndex(right.expr, qVar(idxB)), left.expr)),
              ]),
              [left, right],
            );
          }
          throw new Error(`Unsupported 'in' target type '${rightExpr.ty?.kind}' in Quint contract emitter`);
        }
        if (opRaw === "&&" || opRaw === "||" || opRaw === "==>") {
          const left = this.lowerExpr(e.left as TExpr, ctx, guardSite);
          const right = this.lowerExpr(
            e.right as TExpr,
            withControlDep(ctx, left.untrusted),
            guardSite,
          );
          const qOp = QUINT_BINOPS[opRaw];
          return loweredShortCircuitBinop(opRaw, left, right, qBinop(qOp, left.expr, right.expr));
        }
        if (opRaw === "/" || opRaw === "%") {
          const left = this.lowerExpr(e.left as TExpr, ctx, guardSite);
          const right = this.lowerExpr(e.right as TExpr, ctx, guardSite);
          const helperName = opRaw === "/" ? this.truncDivName : this.truncModName;
          if (opRaw === "/") this.usesTruncDiv = true;
          else this.usesTruncMod = true;
          const divGuard =
            ctx.controlDep || left.untrusted || right.untrusted
              ? qBinop("!=", right.expr, qInt("0"))
              : null;
          return loweredEager(
            qCallGlobal(helperName, [left.expr, right.expr]),
            [left, right],
            divGuard,
            false,
          );
        }
        const op = Object.hasOwn(QUINT_BINOPS, opRaw) ? QUINT_BINOPS[opRaw] : undefined;
        if (!op) {
          throw new Error(`Unsupported binary operator '${opRaw}' in Quint contract emitter`);
        }
        const left = this.lowerExpr(e.left as TExpr, ctx, guardSite);
        const right = this.lowerExpr(e.right as TExpr, ctx, guardSite);
        return loweredEager(qBinop(op, left.expr, right.expr), [left, right]);
      }
      case "conditional": {
        const cond = this.lowerExpr(e.cond as TExpr, ctx, guardSite);
        const branchCtx = withControlDep(ctx, cond.untrusted);
        const thenL = this.lowerExpr(e.then as TExpr, branchCtx, guardSite);
        const elseL = this.lowerExpr(e.else as TExpr, branchCtx, guardSite);
        return loweredConditional(cond, thenL, elseL, qIf(cond.expr, thenL.expr, elseL.expr));
      }
      case "index": {
        const objExpr = e.obj as TExpr;
        const objL = this.lowerExpr(objExpr, ctx, guardSite);
        const idxL = this.lowerExpr(e.idx as TExpr, ctx, guardSite);
        const objTy = this.inferExprTy(objExpr);
        const isArrayIndex = objTy?.kind === "array" || !objTy || objTy.kind === "unknown";
        const boundsGuard =
          isArrayIndex &&
          (ctx.controlDep || objL.untrusted || idxL.untrusted) &&
          !isKnownInBounds(ctx, idxL.expr, objL.expr)
            ? qBinop(
                "and",
                qBinop("<=", qInt("0"), idxL.expr),
                qBinop("<", idxL.expr, qMethod(objL.expr, "length", [])),
              )
            : null;
        return loweredEager(qIndex(objL.expr, idxL.expr), [objL, idxL], boundsGuard, false);
      }
      case "field": {
        const obj = e.obj as TExpr;
        const field = e.field as string;
        const objL = this.lowerExpr(obj, ctx, guardSite);
        const objTy = this.inferExprTy(obj);
        if (field === "length" && objTy?.kind === "array") {
          return loweredEager(qMethod(objL.expr, "length", []), [objL]);
        }
        if (field === "size" && objTy?.kind === "set") {
          return loweredEager(qMethod(objL.expr, "size", []), [objL]);
        }
        if (field === "size" && objTy?.kind === "map") {
          return loweredEager(qMethod(qMethod(objL.expr, "keys", []), "size", []), [objL]);
        }
        if (objTy?.kind === "user") {
          const meta = this.unions.get(objTy.name);
          if (meta && meta.fieldOwners.has(field)) {
            return loweredEager(
              qCallGlobal(`${meta.decl.name}_${sanitizeIdent(field)}`, [objL.expr]),
              [objL],
            );
          }
        }
        return loweredEager(qField(objL.expr, field), [objL]);
      }
      case "call": {
        const bid = (e as { builtinId?: string }).builtinId;
        const fnE = e.fn as TExpr;
        const rawArgs = e.args as TExpr[];
        if (fnE.kind === "field") {
          const obj = fnE.obj as TExpr;
          const objTy = this.inferExprTy(obj);
          const method = fnE.field as string;
          if ((bid === "set.has" || (objTy?.kind === "set" && method === "has")) && rawArgs.length === 1) {
            const objL = this.lowerExpr(obj, ctx, guardSite);
            const argL = this.lowerExpr(rawArgs[0], ctx, guardSite);
            return loweredEager(qMethod(qParen(argL.expr), "in", [objL.expr]), [objL, argL]);
          }
          if ((bid === "map.has" || (objTy?.kind === "map" && method === "has")) && rawArgs.length === 1) {
            const objL = this.lowerExpr(obj, ctx, guardSite);
            const argL = this.lowerExpr(rawArgs[0], ctx, guardSite);
            return loweredEager(
              qMethod(qParen(argL.expr), "in", [qMethod(objL.expr, "keys", [])]),
              [objL, argL],
            );
          }
          if ((bid === "map.get" || (objTy?.kind === "map" && method === "get")) && rawArgs.length === 1) {
            const objL = this.lowerExpr(obj, ctx, guardSite);
            const argL = this.lowerExpr(rawArgs[0], ctx, guardSite);
            const keyGuard =
              ctx.controlDep || objL.untrusted || argL.untrusted
                ? qMethod(qParen(argL.expr), "in", [qMethod(objL.expr, "keys", [])])
                : null;
            return loweredEager(qMethod(objL.expr, "get", [argL.expr]), [objL, argL], keyGuard, false);
          }
          if ((bid === "map.keys" || (objTy?.kind === "map" && method === "keys")) && rawArgs.length === 0) {
            const objL = this.lowerExpr(obj, ctx, guardSite);
            return loweredEager(qMethod(objL.expr, "keys", []), [objL]);
          }
          if ((bid === "array.includes" || (objTy?.kind === "array" && method === "includes")) && rawArgs.length === 1) {
            const objL = this.lowerExpr(obj, ctx, guardSite);
            const needleL = this.lowerExpr(rawArgs[0], ctx, guardSite);
            const idxB = this.binders.create("_idx");
            return loweredEager(
              qMethod(qMethod(objL.expr, "indices", []), "exists", [
                qLambda([idxB], qBinop("==", qIndex(objL.expr, qVar(idxB)), needleL.expr)),
              ]),
              [objL, needleL],
            );
          }
        }
        const loweredArgs = rawArgs.map(a => this.lowerExpr(a, ctx, guardSite));
        const argExprs = loweredArgs.map(a => a.expr);
        if (fnE.kind === "var") {
          const name = String(fnE.name);
          if (this.foldCalls && this.callableDecls.has(name)) {
            this.foldCalls.add(name);
          }
          const callExpr = this.emitCall(name, argExprs);
          const callee = this.callableDecls.get(name);
          const extraWfs: (QExpr | null)[] = [];
          if (callee && (ctx.controlDep || loweredArgs.some(a => a.untrusted))) {
            // 1. Check ALL implicit `nat` parameter constraints BEFORE `callee_requires`.
            for (let j = 0; j < Math.min(callee.params.length, loweredArgs.length); j++) {
              extraWfs.push(
                natGuardForExpr(loweredArgs[j].expr, callee.params[j].ty, {
                  binders: this.binders,
                  records: this.records,
                  aliases: this.aliases,
                  unions: this.unions,
                  sanitizeIdent,
                }),
              );
            }
            // 2. Check explicit `callee_requires` with its model arguments.
            const hasRequires =
              callee.requires.length > 0 &&
              (this.isScanPass || this.availableRequires.has(name));
            if (hasRequires && guardSite) {
              this.emittedRefs.push({
                fn: guardSite.fnName,
                section: "ensures",
                callerKey: guardSite.callerKey,
                callee: name,
                targetKind: "requires",
              });
              const reqKey = `${name}_requires`;
              const reqArgs = [...this.modelArgExprs(reqKey), ...argExprs];
              extraWfs.push(reqArgs.length > 0 ? qCallGlobal(reqKey, reqArgs) : qGlobal(reqKey));
            }
          }
          return loweredEager(callExpr, loweredArgs, combineAnd(extraWfs), false);
        }
        const fnL = this.lowerExpr(fnE, ctx, guardSite);
        return loweredEager(qCallExpr(fnL.expr, argExprs), [fnL, ...loweredArgs], null, false);
      }
      case "checkedUnwrap": {
        const inner = this.lowerExpr(e.expr as TExpr, ctx, guardSite);
        return { ...inner, isTotal: false };
      }
      case "arrayLiteral": {
        const elemLs = (e.elems as TExpr[]).map(x => this.lowerExpr(x, ctx, guardSite));
        return loweredEager(qList(elemLs.map(x => x.expr)), elemLs);
      }
      case "record": {
        const fields = e.fields as { name: string; value: TExpr }[];
        const eTy = this.inferExprTy(e);
        if (eTy?.kind === "user") {
          const meta = this.unions.get(eTy.name);
          if (meta) {
            const discField = fields.find(f => f.name === meta.discriminant);
            if (discField && discField.value.kind === "str") {
              const ctor = meta.ctorName.get(discField.value.value as string);
              if (ctor) {
                const rest = fields.filter(f => f.name !== meta.discriminant);
                if (rest.length === 0) return loweredAtom(qGlobal(ctor));
                const restLs = rest.map(f => ({ name: f.name, lowered: this.lowerExpr(f.value, ctx, guardSite) }));
                return loweredEager(
                  qCallGlobal(ctor, [
                    qRecord(restLs.map(f => ({ name: f.name, value: f.lowered.expr }))),
                  ]),
                  restLs.map(f => f.lowered),
                );
              }
            }
          }
        }
        const fieldLs = fields.map(f => ({ name: f.name, lowered: this.lowerExpr(f.value, ctx, guardSite) }));
        if (e.spread) {
          const baseL = this.lowerExpr(e.spread as TExpr, ctx, guardSite);
          if (fieldLs.length === 0) return baseL;
          return loweredEager(
            qRecord(
              fieldLs.map(f => ({ name: f.name, value: f.lowered.expr })),
              baseL.expr,
            ),
            [baseL, ...fieldLs.map(f => f.lowered)],
          );
        }
        return loweredEager(
          qRecord(fieldLs.map(f => ({ name: f.name, value: f.lowered.expr }))),
          fieldLs.map(f => f.lowered),
        );
      }
      case "forall":
      case "exists":
        return this.lowerQuantifier(e.kind, e.var as string, e.body as TExpr, e.varTy as Ty, ctx, guardSite);
      default:
        throw new Error(`Unsupported expression kind in Quint contract emitter: ${e.kind}`);
    }
  }

  private emitExpr(e: TExpr): QExpr {
    return this.lowerExpr(e, TRUSTED_CTX).expr;
  }

  private tryExtractDefinitionalSpec(fn: TypedFnInfo): TExpr | null {
    for (const ens of fn.ensures) {
      if (ens.kind === "binop" && (ens.op === "===" || ens.op === "==")) {
        const left = ens.left as TExpr;
        const right = ens.right as TExpr;
        let rhs: TExpr | null = null;
        if (left.kind === "var" && left.name === "\\result") rhs = right;
        else if (right.kind === "var" && right.name === "\\result") rhs = left;
        if (rhs && !this.mentionsVar(rhs, "\\result") && !this.mentionsVar(rhs, fn.name)) {
          return rhs;
        }
      }
    }
    return null;
  }

  private rewriteHeadStrict(e: TExpr, xsName: string, fnName: string): TExpr | null {
    const rewrite = (node: TExpr): TExpr | null => {
      if (node.kind === "index" && this.isVarNamed(node.obj as TExpr, xsName) && this.isNumLit(node.idx as TExpr, 0)) {
        return { kind: "var", name: "\\head", ty: node.ty ?? { kind: "unknown" } };
      }
      if (node.kind === "var") {
        if (node.name === xsName || node.name === fnName) return null;
        return node;
      }
      switch (node.kind) {
        case "num": case "bigint": case "str": case "bool": return node;
        case "binop": {
          const left = rewrite(node.left as TExpr);
          const right = rewrite(node.right as TExpr);
          return left && right ? { ...node, left, right } : null;
        }
        case "unop": {
          const expr = rewrite(node.expr as TExpr);
          return expr ? { ...node, expr } : null;
        }
        case "field": {
          const obj = rewrite(node.obj as TExpr);
          return obj ? { ...node, obj } : null;
        }
        case "index": {
          const obj = rewrite(node.obj as TExpr);
          const idx = rewrite(node.idx as TExpr);
          return obj && idx ? { ...node, obj, idx } : null;
        }
        case "conditional": {
          const cond = rewrite(node.cond as TExpr);
          const thenE = rewrite(node.then as TExpr);
          const elseE = rewrite(node.else as TExpr);
          return cond && thenE && elseE ? { ...node, cond, then: thenE, else: elseE } : null;
        }
        case "call": {
          const fnE = rewrite(node.fn as TExpr);
          if (!fnE) return null;
          const args: TExpr[] = [];
          for (const a of node.args as TExpr[]) {
            const ra = rewrite(a);
            if (!ra) return null;
            args.push(ra);
          }
          return { ...node, fn: fnE, args };
        }
        case "record": {
          const spread = node.spread ? rewrite(node.spread as TExpr) : null;
          if (node.spread && !spread) return null;
          const fields: { name: string; value: TExpr }[] = [];
          for (const f of node.fields as { name: string; value: TExpr }[]) {
            const rv = rewrite(f.value);
            if (!rv) return null;
            fields.push({ name: f.name, value: rv });
          }
          return { ...node, spread, fields };
        }
        case "arrayLiteral": {
          const elems: TExpr[] = [];
          for (const el of node.elems as TExpr[]) {
            const re = rewrite(el);
            if (!re) return null;
            elems.push(re);
          }
          return { ...node, elems };
        }
        default:
          return null;
      }
    };
    return rewrite(e);
  }

  private tryEmitFirstMatchFold(fn: TypedFnInfo): QExpr | null {
    const stmts = fn.body;
    if (!stmts || stmts.length < 3) return null;
    if (fn.params.length === 0 || fn.params[0].ty.kind !== "array") return null;
    const xsName = fn.params[0].name;

    const s0 = stmts[0];
    if (
      s0.kind !== "if" ||
      (s0.else as TStmt[]).length !== 0 ||
      (s0.then as TStmt[]).length !== 1 ||
      (s0.then as TStmt[])[0].kind !== "return" ||
      !this.isLengthZeroCheck(s0.cond as TExpr, xsName)
    ) return null;
    const baseExpr = ((s0.then as TStmt[])[0] as Extract<TStmt, { kind: "return" }>).value;
    if (this.mentionsVar(baseExpr, xsName) || this.mentionsVar(baseExpr, fn.name)) return null;

    let idx = 1;
    let headAlias: string | null = null;
    const st1 = stmts[idx];
    if (
      st1.kind === "let" &&
      (st1.init as TExpr).kind === "index" &&
      this.isVarNamed((st1.init as Extract<TExpr, { kind: "index" }>).obj, xsName) &&
      this.isNumLit((st1.init as Extract<TExpr, { kind: "index" }>).idx, 0)
    ) {
      headAlias = st1.name as string;
      idx++;
    }
    if (idx !== stmts.length - 2) return null;

    const branchStmt = stmts[idx];
    const lastStmt = stmts[stmts.length - 1];
    if (
      branchStmt.kind !== "if" ||
      (branchStmt.else as TStmt[]).length !== 0 ||
      (branchStmt.then as TStmt[]).length !== 1 ||
      (branchStmt.then as TStmt[])[0].kind !== "return" ||
      lastStmt.kind !== "return"
    ) return null;

    const recVal = lastStmt.value as TExpr;
    if (
      recVal.kind !== "call" ||
      (recVal.fn as TExpr).kind !== "var" ||
      (recVal.fn as Extract<TExpr, { kind: "var" }>).name !== fn.name ||
      (recVal.args as TExpr[]).length !== fn.params.length ||
      !this.isSlice1((recVal.args as TExpr[])[0], xsName) ||
      !this.matchesUnchangedParams(recVal.args as TExpr[], fn.params, 1)
    ) return null;

    const matchCondRaw = branchStmt.cond as TExpr;
    const matchValRaw = ((branchStmt.then as TStmt[])[0] as Extract<TStmt, { kind: "return" }>).value;

    const cond = headAlias
      ? (!this.mentionsVar(matchCondRaw, xsName) && !this.mentionsVar(matchCondRaw, fn.name) ? matchCondRaw : null)
      : this.rewriteHeadStrict(matchCondRaw, xsName, fn.name);
    const val = headAlias
      ? (!this.mentionsVar(matchValRaw, xsName) && !this.mentionsVar(matchValRaw, fn.name) ? matchValRaw : null)
      : this.rewriteHeadStrict(matchValRaw, xsName, fn.name);
    if (!cond || !val) return null;

    const accB = this.binders.create("_acc");
    const elemB = this.binders.create(headAlias ?? "_h");
    try {
      const baseQ = this.emitExpr(baseExpr);
      const { condQ, valQ } = this.withScope({ [headAlias ?? "\\head"]: elemB }, () => ({
        condQ: this.emitExpr(cond),
        valQ: this.emitExpr(val),
      }));
      const fold = qMethod(this.emitVar(xsName), "foldl", [
        qRecord([{ name: "_found", value: qBool(false) }, { name: "_val", value: baseQ }]),
        qLambda(
          [accB, elemB],
          qIf(
            qField(qVar(accB), "_found"),
            qVar(accB),
            qIf(
              condQ,
              qRecord([{ name: "_found", value: qBool(true) }, { name: "_val", value: valQ }]),
              qVar(accB),
              false,
            ),
            false,
          ),
        ),
      ]);
      return qField(fold, "_val");
    } catch {
      return null;
    }
  }

  private tryEmitStructuralFold(fn: TypedFnInfo): QExpr | null {
    const stmts = fn.body;
    if (!stmts || stmts.length < 2) return null;
    if (fn.returnTy.kind !== "int" && fn.returnTy.kind !== "nat") return null;
    if (fn.params.length === 0 || fn.params[0].ty.kind !== "array") return null;
    const xsName = fn.params[0].name;

    const s0 = stmts[0];
    if (
      s0.kind !== "if" ||
      (s0.else as TStmt[]).length !== 0 ||
      (s0.then as TStmt[]).length !== 1 ||
      (s0.then as TStmt[])[0].kind !== "return"
    ) return null;
    if (!this.isLengthZeroCheck(s0.cond as TExpr, xsName)) return null;
    const baseExpr = ((s0.then as TStmt[])[0] as Extract<TStmt, { kind: "return" }>).value;
    if (this.mentionsVar(baseExpr, xsName) || this.mentionsVar(baseExpr, fn.name)) return null;

    const lets: { name: string; init: TExpr }[] = [];
    for (let i = 1; i < stmts.length - 1; i++) {
      const st = stmts[i];
      if (st.kind !== "let" || st.mutable) return null;
      const rewritten = this.rewriteHeadStrict(st.init as TExpr, xsName, fn.name);
      if (!rewritten) return null;
      lets.push({ name: st.name as string, init: rewritten });
    }
    const last = stmts[stmts.length - 1];
    if (last.kind !== "return") return null;
    const lastVal = last.value as TExpr;
    if (lastVal.kind !== "binop" || lastVal.op !== "+") return null;

    const isExactTailRec = (e: TExpr): boolean =>
      e.kind === "call" &&
      (e.fn as TExpr).kind === "var" &&
      (e.fn as Extract<TExpr, { kind: "var" }>).name === fn.name &&
      (e.args as TExpr[]).length === fn.params.length &&
      this.isSlice1((e.args as TExpr[])[0], xsName) &&
      this.matchesUnchangedParams(e.args as TExpr[], fn.params, 1);

    let term: TExpr | null = null;
    if (isExactTailRec(lastVal.right as TExpr)) term = lastVal.left as TExpr;
    else if (isExactTailRec(lastVal.left as TExpr)) term = lastVal.right as TExpr;
    if (!term) return null;

    const rewrittenTerm = this.rewriteHeadStrict(term, xsName, fn.name);
    if (!rewrittenTerm) return null;

    const accB = this.binders.create("_acc");
    const elB = this.binders.create("_el");
    try {
      const baseQ = this.emitExpr(baseExpr);
      const bodyScope = new Map<string, Binder>([["\\head", elB]]);
      return this.withScope(bodyScope, () => {
        const qLets: QLet[] = [];
        for (const l of lets) {
          const valQ = this.emitExpr(l.init);
          const lb = this.binders.create(l.name);
          this.envStack[this.envStack.length - 1].set(l.name, lb);
          qLets.push({ binder: lb, value: valQ });
        }
        const sumQ = qBinop("+", qVar(accB), qParen(this.emitExpr(rewrittenTerm)), false);
        const bodyQ = qLets.length === 0 ? sumQ : qBlock(qLets, sumQ, 6);
        return qMethod(this.emitVar(xsName), "foldl", [baseQ, qLambda([accB, elB], bodyQ)]);
      });
    } catch {
      return null;
    }
  }

  private matchCons(e: TExpr, isTail: (rhs: TExpr) => boolean): TExpr | null {
    if (
      e.kind === "binop" &&
      e.op === "arrayConcat" &&
      (e.left as TExpr).kind === "arrayLiteral" &&
      ((e.left as Extract<TExpr, { kind: "arrayLiteral" }>).elems.length === 1) &&
      isTail(e.right as TExpr)
    ) {
      return (e.left as Extract<TExpr, { kind: "arrayLiteral" }>).elems[0];
    }
    return null;
  }

  private tryEmitRepeatList(fn: TypedFnInfo): QExpr | null {
    const stmts = fn.body;
    if (!stmts || stmts.length !== 2) return null;
    if (fn.returnTy.kind !== "array" || fn.params.length === 0) return null;
    const nName = fn.params[0].name;
    if (fn.params[0].ty.kind !== "int" && fn.params[0].ty.kind !== "nat") return null;
    const [s0, s1] = stmts;
    if (
      s0.kind !== "if" ||
      (s0.else as TStmt[]).length !== 0 ||
      (s0.then as TStmt[]).length !== 1 ||
      (s0.then as TStmt[])[0].kind !== "return" ||
      !this.isVarZeroCheck(s0.cond as TExpr, nName)
    ) return null;
    const baseVal = ((s0.then as TStmt[])[0] as Extract<TStmt, { kind: "return" }>).value;
    if (baseVal.kind !== "arrayLiteral" || (baseVal.elems as TExpr[]).length !== 0) return null;
    if (s1.kind !== "return") return null;

    const elem = this.matchCons(
      s1.value as TExpr,
      rhs =>
        rhs.kind === "call" &&
        (rhs.fn as TExpr).kind === "var" &&
        (rhs.fn as Extract<TExpr, { kind: "var" }>).name === fn.name &&
        (rhs.args as TExpr[]).length === fn.params.length &&
        this.isSubNum((rhs.args as TExpr[])[0], nName, 1) &&
        this.matchesUnchangedParams(rhs.args as TExpr[], fn.params, 1),
    );
    if (!elem || this.mentionsVar(elem, nName) || this.mentionsVar(elem, fn.name)) return null;
    const accB = this.binders.create("_acc");
    const iB = this.binders.create("_i");
    try {
      const nVar = this.emitVar(nName);
      const fold = qMethod(qCallGlobal("range", [qInt("0"), nVar]), "foldl", [
        qList([]),
        qLambda([accB, iB], qMethod(qVar(accB), "append", [this.emitExpr(elem)])),
      ]);
      // `range(0, n)` for `n < 0` is Quint UB (and counts backwards in TS); guard `n <= 0`.
      return qIf(qBinop("<=", nVar, qInt("0"), false), qList([]), fold);
    } catch {
      return null;
    }
  }

  private tryEmitStructuralListMap(fn: TypedFnInfo): QExpr | null {
    const stmts = fn.body;
    if (!stmts || stmts.length < 3) return null;
    if (fn.returnTy.kind !== "array" || fn.params.length === 0 || fn.params[0].ty.kind !== "array") return null;
    const xsName = fn.params[0].name;
    const s0 = stmts[0];
    if (
      s0.kind !== "if" ||
      (s0.else as TStmt[]).length !== 0 ||
      (s0.then as TStmt[]).length !== 1 ||
      (s0.then as TStmt[])[0].kind !== "return" ||
      !this.isLengthZeroCheck(s0.cond as TExpr, xsName)
    ) return null;
    const baseVal = ((s0.then as TStmt[])[0] as Extract<TStmt, { kind: "return" }>).value;
    if (baseVal.kind !== "arrayLiteral" || (baseVal.elems as TExpr[]).length !== 0) return null;

    let headAlias: string | null = null;
    let restAlias: string | null = null;
    let i = 1;
    while (i < stmts.length && stmts[i].kind === "let") {
      const st = stmts[i] as Extract<TStmt, { kind: "let" }>;
      if (
        headAlias === null &&
        st.init.kind === "index" &&
        this.isVarNamed(st.init.obj as TExpr, xsName) &&
        this.isNumLit(st.init.idx as TExpr, 0)
      ) {
        headAlias = st.name;
      } else if (
        restAlias === null &&
        st.init.kind === "call" &&
        (st.init.fn as TExpr).kind === "var" &&
        (st.init.fn as Extract<TExpr, { kind: "var" }>).name === fn.name &&
        (st.init.args as TExpr[]).length === fn.params.length &&
        this.isSlice1((st.init.args as TExpr[])[0], xsName) &&
        this.matchesUnchangedParams(st.init.args as TExpr[], fn.params, 1)
      ) {
        restAlias = st.name;
      } else {
        return null;
      }
      i++;
    }
    if (!headAlias || !restAlias) return null;

    const isRest = (rhs: TExpr): boolean => this.isVarNamed(rhs, restAlias!);
    const isElementPure = (e: TExpr): boolean =>
      !this.mentionsVar(e, xsName) && !this.mentionsVar(e, restAlias!) && !this.mentionsVar(e, fn.name);

    const branches: { cond: TExpr; elem: TExpr }[] = [];
    while (i < stmts.length - 1) {
      const st = stmts[i];
      if (
        st.kind !== "if" ||
        (st.else as TStmt[]).length !== 0 ||
        (st.then as TStmt[]).length !== 1 ||
        (st.then as TStmt[])[0].kind !== "return"
      ) return null;
      const retVal = ((st.then as TStmt[])[0] as Extract<TStmt, { kind: "return" }>).value;
      const elem = this.matchCons(retVal, isRest);
      if (!elem || !isElementPure(st.cond as TExpr) || !isElementPure(elem)) return null;
      branches.push({ cond: st.cond as TExpr, elem });
      i++;
    }
    const last = stmts[stmts.length - 1];
    if (last.kind !== "return") return null;
    const defaultElem = this.matchCons(last.value as TExpr, isRest);
    if (!defaultElem || !isElementPure(defaultElem)) return null;

    const accB = this.binders.create("_acc");
    const headB = this.binders.create(headAlias);
    try {
      const exprQ = this.withScope({ [headAlias]: headB }, () => {
        let cur = this.emitExpr(defaultElem);
        for (let b = branches.length - 1; b >= 0; b--) {
          cur = qIf(this.emitExpr(branches[b].cond), this.emitExpr(branches[b].elem), cur);
        }
        return cur;
      });
      return qMethod(this.emitVar(xsName), "foldl", [
        qList([]),
        qLambda([accB, headB], qMethod(qVar(accB), "append", [exprQ])),
      ]);
    } catch {
      return null;
    }
  }

  private tryEmitSliceUpdate(fn: TypedFnInfo): QExpr | null {
    const stmts = fn.body;
    if (!stmts || stmts.length !== 3) return null;
    if (fn.returnTy.kind !== "array" || fn.params.length < 3) return null;
    if (fn.params[0].ty.kind !== "array") return null;
    if (fn.params[1].ty.kind !== "int" && fn.params[1].ty.kind !== "nat") return null;
    if (fn.params[2].ty.kind !== "int" && fn.params[2].ty.kind !== "nat") return null;
    const xsName = fn.params[0].name;
    const startName = fn.params[1].name;
    const kName = fn.params[2].name;
    const [s0, s1, s2] = stmts;

    if (
      s0.kind !== "if" ||
      (s0.else as TStmt[]).length !== 0 ||
      (s0.then as TStmt[]).length !== 1 ||
      (s0.then as TStmt[])[0].kind !== "return" ||
      !this.isLengthZeroCheck(s0.cond as TExpr, xsName)
    ) return null;
    const baseVal = ((s0.then as TStmt[])[0] as Extract<TStmt, { kind: "return" }>).value;
    if (baseVal.kind !== "arrayLiteral" || (baseVal.elems as TExpr[]).length !== 0) return null;

    if (
      s1.kind !== "if" ||
      (s1.else as TStmt[]).length !== 0 ||
      (s1.then as TStmt[]).length !== 2 ||
      !this.isVarZeroCheck(s1.cond as TExpr, startName)
    ) return null;

    const [s1a, s1b] = s1.then as TStmt[];
    if (
      s1a.kind !== "if" ||
      (s1a.else as TStmt[]).length !== 0 ||
      (s1a.then as TStmt[]).length !== 1 ||
      (s1a.then as TStmt[])[0].kind !== "return" ||
      !this.isVarNamed(((s1a.then as TStmt[])[0] as Extract<TStmt, { kind: "return" }>).value, xsName) ||
      !this.isVarZeroCheck(s1a.cond as TExpr, kName)
    ) return null;

    if (s1b.kind !== "return" || s2.kind !== "return") return null;

    const isActiveRec = (rhs: TExpr): boolean =>
      rhs.kind === "call" &&
      (rhs.fn as TExpr).kind === "var" &&
      (rhs.fn as Extract<TExpr, { kind: "var" }>).name === fn.name &&
      (rhs.args as TExpr[]).length === fn.params.length &&
      this.isSlice1((rhs.args as TExpr[])[0], xsName) &&
      this.isNumLit((rhs.args as TExpr[])[1], 0) &&
      this.isSubNum((rhs.args as TExpr[])[2], kName, 1) &&
      this.matchesUnchangedParams(rhs.args as TExpr[], fn.params, 3);

    const isSkipRec = (rhs: TExpr): boolean =>
      rhs.kind === "call" &&
      (rhs.fn as TExpr).kind === "var" &&
      (rhs.fn as Extract<TExpr, { kind: "var" }>).name === fn.name &&
      (rhs.args as TExpr[]).length === fn.params.length &&
      this.isSlice1((rhs.args as TExpr[])[0], xsName) &&
      this.isSubNum((rhs.args as TExpr[])[1], startName, 1) &&
      this.isVarNamed((rhs.args as TExpr[])[2], kName) &&
      this.matchesUnchangedParams(rhs.args as TExpr[], fn.params, 3);

    const newElem = this.matchCons(s1b.value as TExpr, isActiveRec);
    const keepElem = this.matchCons(s2.value as TExpr, isSkipRec);
    if (!newElem || !keepElem) return null;
    if (
      this.mentionsVar(newElem, xsName) ||
      this.mentionsVar(newElem, startName) ||
      this.mentionsVar(newElem, kName) ||
      this.mentionsVar(newElem, fn.name)
    ) return null;
    if (
      keepElem.kind !== "index" ||
      !this.isVarNamed(keepElem.obj as TExpr, xsName) ||
      !this.isNumLit(keepElem.idx as TExpr, 0)
    ) return null;

    const accB = this.binders.create("_acc");
    const iB = this.binders.create("_i");
    try {
      const xsQ = this.emitVar(xsName);
      const stQ = this.emitVar(startName);
      const kQ = this.emitVar(kName);
      const condQ = qBinop(
        "and",
        qBinop("<=", stQ, qVar(iB), false),
        qBinop("<", qVar(iB), qBinop("+", stQ, kQ, false), false),
        false,
      );
      return qMethod(qCallGlobal("range", [qInt("0"), qMethod(xsQ, "length", [])]), "foldl", [
        qList([]),
        qLambda(
          [accB, iB],
          qIf(
            condQ,
            qMethod(qVar(accB), "append", [this.emitExpr(newElem)]),
            qMethod(qVar(accB), "append", [qIndex(xsQ, qVar(iB))]),
            false,
          ),
        ),
      ]);
    } catch {
      return null;
    }
  }

  /**
   * Lower `//@ ensures` clauses as one ordered conjunction with cross-clause
   * control dependence on `\result`, unconditionally guarding speculative partial
   * operations while preserving 1-to-1 clause layout for mutation previews.
   */
  private lowerEnsuresClauses(ensures: readonly TExpr[], fnName: string, callerKey: string): QExpr[] {
    let curCtx = untrustedCtx(["\\result"]);
    const clauses: QExpr[] = [];
    for (const e of ensures) {
      const lowered = this.lowerExpr(e, curCtx, { fnName, callerKey });
      const body = qParen(lowered.expr);
      clauses.push(lowered.wf ? qBinop("and", lowered.wf, body) : body);
      curCtx = withControlDep(curCtx, lowered.untrusted);
    }
    return clauses;
  }

  private tryEmitFoldBody(fn: TypedFnInfo): QExpr | null {
    // Structural folds represent pure mathematical functions; never lower impure bodies (e.g. havoc).
    if (fn.isPure === false) return null;
    return (
      this.tryEmitStructuralFold(fn) ??
      this.tryEmitFirstMatchFold(fn) ??
      this.tryEmitRepeatList(fn) ??
      this.tryEmitStructuralListMap(fn) ??
      this.tryEmitSliceUpdate(fn)
    );
  }

  private collectFoldBodyCalls(fn: TypedFnInfo): Set<string> {
    const calls = new Set<string>();
    const prev = this.foldCalls;
    this.foldCalls = calls;
    try {
      const body = this.withDefScope(fn.name, fn.params, [], () => this.tryEmitFoldBody(fn));
      return body ? calls : new Set();
    } catch {
      return new Set();
    } finally {
      this.foldCalls = prev;
    }
  }

  private tryPlanResultDomain(decl: CallableDecl, callerKey: string): QExpr | null {
    const refMark = this.emittedRefs.length;
    const plan = planResultDomain(
      this.resolveTy(decl.returnTy) ?? decl.returnTy,
      decl.ensures,
      this.enumerationOps({ fnName: decl.name, callerKey }),
    );
    if (!plan) {
      this.emittedRefs.length = refMark;
      return null;
    }
    this.pruneUnusedRequiresRefs(refMark, [plan.expr]);
    return plan.expr;
  }

  private selectDeclarations(): CallableDecl[] {
    const queue: string[] = [];
    const wanted = new Set<string>();

    if (!this.options.include || this.options.include.length === 0) {
      for (const fn of this.mod.functions) {
        wanted.add(fn.name);
        queue.push(fn.name);
      }
    } else {
      for (const name of this.options.include) {
        if (!this.callableDecls.has(name)) {
          this.diagnostics.push({
            severity: "error",
            fn: name,
            section: "helper",
            message: `Included function '${name}' does not exist in module`,
          });
          continue;
        }
        if (!wanted.has(name)) {
          wanted.add(name);
          queue.push(name);
        }
      }
    }

    while (queue.length > 0) {
      const cur = this.callableDecls.get(queue.shift()!)!;
      const refs = new Set<string>();
      for (const r of cur.requires) this.collectLocalCalls(r, refs);
      for (const e of cur.ensures) this.collectLocalCalls(e, refs);
      const frozen = this.options.frozenUniverses?.get(cur.name);
      if (frozen) {
        for (const dep of frozen.localDeps) refs.add(dep);
      }
      if (this.options.explainProbe && this.options.explainProbe.fnName === cur.name) {
        for (const e of this.options.explainProbe.originalFn.ensures) this.collectLocalCalls(e, refs);
      }
      if (!cur.isExtern && cur.fn && !this.tryExtractDefinitionalSpec(cur.fn)) {
        for (const c of this.collectFoldBodyCalls(cur.fn)) refs.add(c);
      }
      for (const ref of refs) {
        if (!wanted.has(ref) && this.callableDecls.has(ref)) {
          wanted.add(ref);
          queue.push(ref);
        }
      }
    }

    const selectedExterns = [...this.pureExterns.values()]
      .filter(e => wanted.has(e.flat))
      .map(e => this.callableDecls.get(e.flat)!);
    const selectedFns = this.mod.functions
      .filter(f => wanted.has(f.name))
      .map(f => this.callableDecls.get(f.name)!);
    return [...selectedExterns, ...selectedFns];
  }

  /**
   * First pass discovers which definitions lower to scalars and which referenced
   * local/extern functions remain abstract or unlowered, then propagates typed
   * interpretation parameters (`model_<fn>`) transitively across callers.
   */
  private planParameters(): void {
    const scan = new QuintEmitter(this.mod, this.options, true);
    scan.emitFunctions();
    this.availableRequires = new Set(scan.emittedRequires);

    const emittedEnsuresSet = new Set(scan.emittedEnsures);
    const inputs = new Set<string>();
    for (const ref of scan.emittedRefs) {
      if (ref.targetKind !== "fn") continue;
      const callee = ref.callee;
      if (scan.emittedPureFns.has(callee)) continue;
      const decl = this.callableDecls.get(callee);
      if (!decl || decl.returnTy.kind === "void") continue;
      if (!decl.isExtern && (decl.fn?.isPure === false || !emittedEnsuresSet.has(callee))) continue;
      inputs.add(callee);
    }

    const used = new Set<string>(QUINT_RESERVED);
    for (const b of [
      "res", "_res", "_r", "_acc", "_el", "_i", "_h", "_idx", "_s", "_nat",
      "_exact", "_starts", "_b", "_v", "_orig", "_mut",
    ]) used.add(b);
    for (const tok of JSON.stringify(this.mod).match(/[A-Za-z_][A-Za-z_0-9]*/g) ?? []) used.add(tok);
    for (const decl of this.callableDecls.values()) {
      for (const p of decl.params) used.add(sanitizeBinderHint(p.name));
    }

    for (const id of [...inputs].sort()) {
      const decl = this.callableDecls.get(id)!;
      let paramTys: string[];
      let retTy: string;
      try {
        paramTys = decl.params.map(p => this.emitTy(p.ty));
        retTy = this.emitTy(decl.returnTy);
      } catch {
        inputs.delete(id);
        continue;
      }
      let name = `model_${id}`;
      while (used.has(name)) name += "_";
      used.add(name);
      this.params.set(id, {
        name,
        ty: paramTys.length > 0 ? `(${paramTys.join(", ")}) => ${retTy}` : retTy,
        value: paramTys.length === 0,
      });
    }

    const free = new Map<string, Set<string>>();
    let changed = true;
    while (changed) {
      changed = false;
      for (const ref of scan.emittedRefs) {
        const target = free.get(ref.callerKey) ?? new Set<string>();
        free.set(ref.callerKey, target);
        const deps: Iterable<string> =
          ref.targetKind === "requires"
            ? (free.get(`${ref.callee}_requires`) ?? [])
            : inputs.has(ref.callee)
              ? [ref.callee]
              : (free.get(ref.callee) ?? []);
        for (const id of deps) {
          if (!target.has(id)) {
            target.add(id);
            changed = true;
          }
        }
      }
    }

    for (const [key, ids] of free) {
      if (ids.size > 0) this.needs.set(key, [...ids].sort());
    }
    for (const id of scan.emittedOracles) {
      const validDeps = this.needs.get(`${id}_valid`) ?? [];
      const ensDeps = this.needs.get(`${id}_ensures`) ?? [];
      const origDeps = this.options.explainProbe?.fnName === id
        ? (this.needs.get(`__lsq_orig_ensures:${id}`) ?? [])
        : [];
      const merged = [...new Set([...validDeps, ...ensDeps, ...origDeps])].sort();
      if (merged.length > 0) this.needs.set(`${id}_valid`, merged);
    }
    for (const id of scan.emittedCandidates) {
      const uDeps = this.needs.get(`${id}_universe`) ?? [];
      const eDeps = this.needs.get(`${id}_ensures`) ?? [];
      const merged = [...new Set([...uDeps, ...eDeps])].sort();
      if (merged.length > 0) this.needs.set(`${id}_candidates`, merged);
    }
  }

  private isResultField(e: TExpr): string | null {
    if (e.kind === "field" && this.isVarNamed(e.obj as TExpr, "\\result")) {
      return e.field as string;
    }
    return null;
  }

  private freshLocalName(base: string, used: Set<string>): string {
    let name = base;
    while (used.has(name) || QUINT_RESERVED.has(name)) {
      name = `_${name}`;
    }
    used.add(name);
    return name;
  }

  private validateCandidateRecord(fn: TypedFnInfo): TypeDeclInfo {
    if (fn.returnTy.kind !== "user") {
      throw new Error(
        `Candidate generation requires '${fn.name}' to return a flat record type; found '${describeTy(fn.returnTy)}'`,
      );
    }
    const recordDecl = this.records.get(fn.returnTy.name);
    if (!recordDecl || !recordDecl.fields || recordDecl.fields.length === 0) {
      throw new Error(
        `Candidate generation requires '${fn.name}' to return a declared non-empty flat record type; found '${fn.returnTy.name}'`,
      );
    }
    for (const f of recordDecl.fields) {
      if (f.optional) {
        throw new Error(
          `Candidate generation for '${fn.name}' does not support optional field '${recordDecl.name}.${f.name}'`,
        );
      }
      if (!isSupportedCandidateFieldTy(f.type)) {
        throw new Error(
          `Candidate generation for '${fn.name}' only supports flat records of bool, int, and plain string fields; field '${recordDecl.name}.${f.name}' has unsupported type '${describeTy(f.type)}'`,
        );
      }
    }
    return recordDecl;
  }

  private extractCandidateFieldExprs(fn: TypedFnInfo, recordDecl: TypeDeclInfo): Map<string, TExpr> {
    const validFieldNames = new Set((recordDecl.fields ?? []).map(f => f.name));
    const fieldExprs = new Map<string, TExpr>();
    let hasWholeRecordEq = false;

    for (const ens of fn.ensures) {
      for (const conjunct of splitAnd(ens)) {
        if (conjunct.kind !== "binop" || (conjunct.op !== "===" && conjunct.op !== "==")) continue;
        const left = conjunct.left as TExpr;
        const right = conjunct.right as TExpr;

        if (this.isVarNamed(left, "\\result") || this.isVarNamed(right, "\\result")) {
          hasWholeRecordEq = true;
          continue;
        }

        const leftField = this.isResultField(left);
        const rightField = this.isResultField(right);
        if (leftField && rightField) {
          throw new Error(
            `Candidate defining equality for '${fn.name}' field '${leftField}' must not depend on '\\result'`,
          );
        }
        const fieldName = leftField ?? rightField;
        if (!fieldName) continue;
        if (!validFieldNames.has(fieldName)) {
          throw new Error(
            `Candidate defining equality for '${fn.name}' references unknown field '${recordDecl.name}.${fieldName}'`,
          );
        }
        const rhs = leftField ? right : left;
        if (this.mentionsVar(rhs, "\\result")) {
          throw new Error(
            `Candidate defining equality for '${fn.name}' field '${fieldName}' must not reference '\\result' on the right-hand side`,
          );
        }
        if (fieldExprs.has(fieldName)) {
          throw new Error(
            `Candidate generation for '${fn.name}' found duplicate defining equalities for field '${fieldName}'`,
          );
        }
        fieldExprs.set(fieldName, rhs);
      }
    }

    if (hasWholeRecordEq) {
      throw new Error(
        `Whole-record equality '\\result === ...' is not supported by --candidates for '${fn.name}'; provide one unconditional '\\result.<field> === <expr>' clause per field`,
      );
    }

    const missing = (recordDecl.fields ?? [])
      .map(f => f.name)
      .filter(name => !fieldExprs.has(name));
    if (missing.length > 0) {
      throw new Error(
        `Candidate generation for '${fn.name}' requires one unconditional '\\result.<field> === <expr>' clause per field of '${recordDecl.name}'; missing: ${missing.join(", ")}`,
      );
    }

    return fieldExprs;
  }

  private collectStableModuleSymbols(): Set<string> {
    const names = new Set<string>();
    for (const fn of this.mod.functions) {
      names.add(fn.name);
      names.add(`${fn.name}_requires`);
      names.add(`${fn.name}_ensures`);
      names.add(`${fn.name}_valid`);
      names.add(`${fn.name}_universe`);
      names.add(`${fn.name}_candidates`);
    }
    for (const ext of this.pureExterns.values()) {
      names.add(ext.flat);
      names.add(`${ext.flat}_requires`);
      names.add(`${ext.flat}_ensures`);
      names.add(`${ext.flat}_valid`);
    }
    for (const td of this.mod.typeDecls) {
      names.add(td.name);
      const u = this.unions.get(td.name);
      if (u && td.variants) {
        for (const v of td.variants) {
          const ctor = u.ctorName.get(v.name);
          if (ctor) names.add(ctor);
          names.add(`${td.name}_is_${sanitizeIdent(v.name)}`);
        }
        for (const fname of u.fieldOwners.keys()) {
          names.add(`${td.name}_${sanitizeIdent(fname)}`);
        }
      }
    }
    return names;
  }

  private collectModuleScopeNames(includeArith = true): Set<string> {
    const names = this.collectStableModuleSymbols();
    for (const mp of this.params.values()) {
      names.add(mp.name);
    }
    for (const sym of this.emittedSymbols) {
      names.add(sym.name);
    }
    if (includeArith) {
      names.add(this.truncDivName);
      names.add(this.truncModName);
    }
    return names;
  }

  private initArithHelperNames(): void {
    // Allocate helper names strictly from stable module-level declarations (and Quint
    // reserved words) so contract-clause mutations — such as removing a string literal
    // containing "__lsq_truncMod" — never rename helpers referenced by frozen universes.
    const used = new Set<string>([...this.collectStableModuleSymbols(), ...QUINT_RESERVED]);
    const fresh = (base: string): string => {
      let name = base;
      while (used.has(name)) name += "_";
      used.add(name);
      return name;
    };
    this.truncDivName = fresh("__lsq_truncDiv");
    this.truncModName = fresh("__lsq_truncMod");
  }

  private emitArithHelpers(): string[] {
    const out: string[] = [];
    if (this.usesTruncDiv) {
      const h = buildTruncDivHelper(this.truncDivName, this.binders);
      out.push(
        renderPureDef({
          name: h.name,
          params: h.params,
          retTy: "int",
          clauses: [h.body],
          inlineBody: true,
        }).code,
      );
      out.push("");
      this.emittedSymbols.push({ name: h.name, kind: "arithmetic helper" });
    }
    if (this.usesTruncMod) {
      const h = buildTruncModHelper(this.truncModName, this.binders);
      out.push(
        renderPureDef({
          name: h.name,
          params: h.params,
          retTy: "int",
          clauses: [h.body],
          inlineBody: true,
        }).code,
      );
      out.push("");
      this.emittedSymbols.push({ name: h.name, kind: "arithmetic helper" });
    }
    return out;
  }

  private emitCandidateHelpers(
    fn: TypedFnInfo,
    retTy: string,
    ensuresEmitted: boolean,
  ): string[] {
    const out: string[] = [];
    const recordDecl = this.validateCandidateRecord(fn);

    if (fn.ensures.length === 0) {
      throw new Error(`Candidate generation requires '${fn.name}' to have at least one ensures postcondition`);
    }
    if (!ensuresEmitted) {
      throw new Error(`Candidate generation requires '${fn.name}_ensures' to emit cleanly`);
    }

    const universeKey = `${fn.name}_universe`;
    const candidatesKey = `${fn.name}_candidates`;
    const ensKey = `${fn.name}_ensures`;
    const moduleScope = this.collectModuleScopeNames();

    const frozen = this.options.frozenUniverses?.get(fn.name);
    let universeCode: string;
    let localDeps: string[];
    let universeUsesTruncDiv = false;
    let universeUsesTruncMod = false;

    if (frozen) {
      if (frozen.recordName !== recordDecl.name) {
        throw new Error(
          `Frozen candidate universe for '${fn.name}' expected record '${frozen.recordName}', found '${recordDecl.name}'`,
        );
      }
      universeCode = frozen.code;
      localDeps = [...frozen.localDeps];
      universeUsesTruncDiv = Boolean(frozen.usesTruncDiv);
      universeUsesTruncMod = Boolean(frozen.usesTruncMod);
      if (universeUsesTruncDiv) this.usesTruncDiv = true;
      if (universeUsesTruncMod) this.usesTruncMod = true;
      for (const callee of localDeps) {
        this.emittedRefs.push({
          fn: fn.name,
          section: "candidates",
          callerKey: universeKey,
          callee,
          targetKind: "fn",
        });
      }
      if (!this.isScanPass && frozen.modelParams !== undefined) {
        const curModelParams = (this.needs.get(universeKey) ?? []).map(id => ({
          id,
          name: this.params.get(id)!.name,
        }));
        const same =
          curModelParams.length === frozen.modelParams.length &&
          curModelParams.every(
            (mp, i) => mp.id === frozen.modelParams![i].id && mp.name === frozen.modelParams![i].name,
          );
        if (!same) {
          throw new Error(
            `Frozen candidate universe '${fn.name}_universe' interpretation parameters changed under this mutation`,
          );
        }
      }
    } else {
      const fieldExprs = this.extractCandidateFieldExprs(fn, recordDecl);
      const fields = recordDecl.fields!;
      const prevDiv = this.usesTruncDiv;
      const prevMod = this.usesTruncMod;
      this.usesTruncDiv = false;
      this.usesTruncMod = false;

      universeCode = this.withDefScope(universeKey, fn.params, [], ({ allBinders, paramBinders }) => {
        const localOpts = { collisionStyle: "prefix-underscore" as const, avoid: moduleScope };
        const exactB = this.binders.create("_exact", localOpts);
        const startsB = this.binders.create("_starts", localOpts);
        const baseB = this.binders.create("_b", localOpts);

        const exactFields = fields.map(f => ({
          name: f.name,
          value: this.emitExpr(fieldExprs.get(f.name)!),
        }));
        const sameTypeBinders = fn.params
          .map((p, idx) => ({ p, binder: paramBinders[idx] }))
          .filter(({ p }) => p.ty.kind === "user" && p.ty.name === recordDecl.name)
          .map(({ binder }) => binder);

        const startElems: QExpr[] = [qVar(exactB), ...sameTypeBinders.map(qVar)];
        let unionChain: QExpr | null = null;
        for (let idx = 0; idx < fields.length; idx++) {
          const f = fields[idx];
          const fTy = this.resolveTy(f.type) ?? f.type;
          const inputVals = sameTypeBinders.map(pb => qField(qVar(pb), f.name));
          let trialSet: QExpr;
          if (fTy!.kind === "bool") {
            trialSet = qCallGlobal("Set", [qBool(false), qBool(true)]);
          } else if (fTy!.kind === "int" || fTy!.kind === "nat") {
            trialSet = qCallGlobal("Set", [
              ...inputVals,
              qInt("0"),
              qBinop("-", qField(qVar(baseB), f.name), qInt("1"), false),
              qBinop("+", qField(qVar(baseB), f.name), qInt("1"), false),
            ]);
            if (fTy!.kind === "nat") {
              const natB = this.binders.create("_nat", localOpts);
              trialSet = qMethod(trialSet, "filter", [
                qLambda([natB], qBinop(">=", qVar(natB), qInt("0"), false)),
              ]);
            }
          } else {
            trialSet = qCallGlobal("Set", [...inputVals, qStr(""), qStr("__other__")]);
          }
          const valB = this.binders.create("_v", localOpts);
          const mapped = qMethod(trialSet, "map", [
            qLambda([valB], qRecord([{ name: f.name, value: qVar(valB) }], qVar(baseB))),
          ]);
          unionChain =
            idx === 0
              ? mapped
              : qMethod(unionChain!, "union", [mapped], { newlineDotIndent: 10 });
        }

        const universeBody = qBlock(
          [
            { binder: exactB, value: qRecord(exactFields, undefined, 6) },
            { binder: startsB, value: qCallGlobal("Set", startElems) },
          ],
          qMethod(
            qVar(startsB),
            "union",
            [
              qMethod(
                qMethod(qVar(startsB), "map", [qLambda([baseB], unionChain!, 8, 6)]),
                "flatten",
                [],
              ),
            ],
            { newlineArgsIndent: 6 },
          ),
          4,
        );

        return renderPureDef({
          kind: "val",
          name: universeKey,
          params: allBinders,
          retTy: `Set[${retTy}]`,
          clauses: [universeBody],
          inlineBody: true,
        }).code;
      });

      universeUsesTruncDiv = this.usesTruncDiv;
      universeUsesTruncMod = this.usesTruncMod;
      this.usesTruncDiv = prevDiv || universeUsesTruncDiv;
      this.usesTruncMod = prevMod || universeUsesTruncMod;

      const depSet = this.recordLocalCalls(fn.name, "candidates", [...fieldExprs.values()], universeKey);
      localDeps = [...depSet];
    }

    const candidatesCode = this.withDefScope(
      candidatesKey,
      fn.params,
      [],
      ({ allBinders, paramBinders, modelBinders }) => {
        const rB = this.binders.create("_r", { collisionStyle: "prefix-underscore", avoid: moduleScope });
        const universeArgs: QExpr[] = [...this.modelArgExprs(universeKey, modelBinders), ...paramBinders.map(qVar)];
        const universeRef: QExpr =
          universeArgs.length > 0 ? qCallGlobal(universeKey, universeArgs) : qGlobal(universeKey);
        const ensArgs: QExpr[] = [
          ...this.modelArgExprs(ensKey, modelBinders),
          ...paramBinders.map(qVar),
          qVar(rB),
        ];
        const body = qMethod(universeRef, "filter", [qLambda([rB], qCallGlobal(ensKey, ensArgs))]);
        return renderPureDef({
          kind: "val",
          name: candidatesKey,
          params: allBinders,
          retTy: `Set[${retTy}]`,
          clauses: [body],
        }).code;
      },
    );

    out.push(`  // Finite candidate universe derived from ${fn.name}'s LemmaScript contract`);
    out.push(universeCode);
    out.push("");
    out.push(`  // Finite contract-filtered candidates for ${fn.name}`);
    out.push(candidatesCode);
    out.push("");

    const modelParams = !this.isScanPass
      ? (this.needs.get(universeKey) ?? []).map(id => ({ id, name: this.params.get(id)!.name }))
      : undefined;
    this.candidateUniverses.set(fn.name, {
      code: universeCode,
      localDeps,
      recordName: recordDecl.name,
      ...(modelParams !== undefined ? { modelParams } : {}),
      ...(universeUsesTruncDiv ? { usesTruncDiv: true } : {}),
      ...(universeUsesTruncMod ? { usesTruncMod: true } : {}),
    });
    this.emittedCandidates.push(fn.name);
    this.emittedSymbols.push({ name: `${fn.name}_universe`, kind: "candidate helper" });
    this.emittedSymbols.push({ name: `${fn.name}_candidates`, kind: "candidate helper" });

    return out;
  }

  private emitFunctions(): string[] {
    const out: string[] = [];
    const targetDecls = this.selectDeclarations();
    const targetNames = new Set(targetDecls.map(d => d.name));

    const candidateSet = new Set<string>();
    for (const rawName of this.options.candidates ?? []) {
      const name = rawName.trim();
      if (!name || candidateSet.has(name)) continue;
      candidateSet.add(name);
      if (!this.localFns.has(name)) {
        this.diagnostics.push({
          severity: "error",
          fn: name,
          section: "candidates",
          message: `Candidate function '${name}' does not exist in module`,
        });
      } else if (!targetNames.has(name)) {
        this.diagnostics.push({
          severity: "error",
          fn: name,
          section: "candidates",
          message: `Candidate function '${name}' is excluded by --include`,
        });
      }
    }

    for (const decl of targetDecls) {
      const hasContracts = decl.requires.length > 0 || decl.ensures.length > 0;
      const wantsCandidates = !decl.isExtern && candidateSet.has(decl.name);

      let retTy: string;
      try {
        for (const p of decl.params) this.emitTy(p.ty);
        retTy = this.emitTy(decl.returnTy);
      } catch (err) {
        const msg = err instanceof Error ? err.message : String(err);
        if (hasContracts || decl.isExtern || wantsCandidates || this.options.include?.includes(decl.name)) {
          this.diagnostics.push({ severity: "error", fn: decl.name, section: "type", message: msg });
          out.push(`  // Note: ${decl.name} omitted (${msg})`);
          out.push("");
        }
        continue;
      }

      if (decl.requires.length > 0) {
        try {
          const reqKey = `${decl.name}_requires`;
          const defCode = this.withDefScope(reqKey, decl.params, [], ({ allBinders }) => {
            const reqClauses = decl.requires.map(r => qParen(this.emitExpr(r)));
            return renderPureDef({
              name: reqKey,
              params: allBinders,
              retTy: "bool",
              clauses: reqClauses,
              clauseJoiner: " and ",
            }).code;
          });
          out.push(defCode);
          out.push("");
          this.emittedRequires.push(decl.name);
          this.emittedSymbols.push({ name: reqKey, kind: "requires predicate" });
          this.recordLocalCalls(decl.name, "requires", decl.requires);
        } catch (err) {
          const msg = err instanceof Error ? err.message : String(err);
          this.diagnostics.push({ severity: "error", fn: decl.name, section: "requires", message: msg });
          out.push(`  // Note: ${decl.name}_requires omitted (${msg})`);
          out.push("");
        }
      }

      if (!decl.isExtern && decl.fn) {
        const defSpec = this.tryExtractDefinitionalSpec(decl.fn);
        if (defSpec) {
          try {
            const defCode = this.withDefScope(decl.name, decl.params, [], ({ allBinders }) =>
              renderPureDef({
                name: decl.name,
                params: allBinders,
                retTy,
                clauses: [this.emitExpr(defSpec)],
              }).code,
            );
            out.push(defCode);
            out.push("");
            this.emittedPureFns.add(decl.name);
            this.emittedSymbols.push({ name: decl.name, kind: "pure helper" });
            const callees = this.recordLocalCalls(decl.name, "helper", [defSpec]);
            this.recordHelperMeta(decl.name, defCode, callees);
          } catch {
            // Diagnosed cleanly when emitting `<fn>_ensures` below
          }
        } else {
          const foldCalls = new Set<string>();
          this.foldCalls = foldCalls;
          let defCode: string | null = null;
          try {
            defCode = this.withDefScope(decl.name, decl.params, [], ({ allBinders }) => {
              const foldBody = this.tryEmitFoldBody(decl.fn!);
              if (!foldBody) return null;
              return renderPureDef({
                name: decl.name,
                params: allBinders,
                retTy,
                clauses: [foldBody],
              }).code;
            });
          } finally {
            this.foldCalls = null;
          }
          if (defCode) {
            out.push(defCode);
            out.push("");
            this.emittedPureFns.add(decl.name);
            this.emittedSymbols.push({ name: decl.name, kind: "pure helper" });
            for (const callee of foldCalls) {
              this.emittedRefs.push({
                fn: decl.name,
                section: "helper",
                callerKey: decl.name,
                callee,
                targetKind: "fn",
              });
            }
            this.recordHelperMeta(decl.name, defCode, foldCalls);
          }
        }
      }

      let ensuresEmitted = false;
      if (decl.ensures.length > 0) {
        const resHint = this.resultName(decl);
        const ensKey = `${decl.name}_ensures`;
        try {
          const ensCode = this.withDefScope(
            ensKey,
            decl.params,
            [{ sourceName: "\\result", binder: this.binders.create(resHint, { ty: retTy, avoid: this.typeNames }) }],
            ({ allBinders }) => {
              const clauses = this.lowerEnsuresClauses(decl.ensures, decl.name, ensKey);
              return renderPureDef({
                name: ensKey,
                params: allBinders,
                retTy: "bool",
                clauses,
                clauseJoiner: " and\n    ",
              }).code;
            },
          );
          out.push(ensCode);
          out.push("");
          ensuresEmitted = true;
          this.emittedEnsures.push(decl.name);
          this.emittedSymbols.push({ name: ensKey, kind: "ensures predicate" });
          this.recordLocalCalls(decl.name, "ensures", decl.ensures);

          const probe = this.options.explainProbe;
          const validKey = `${decl.name}_valid`;
          const resolvedRetTy = this.resolveTy(decl.returnTy) ?? decl.returnTy;
          const resolvedOrigRetTy = probe ? (this.resolveTy(probe.originalFn.returnTy) ?? probe.originalFn.returnTy) : undefined;
          if (
            probe &&
            probe.fnName === decl.name &&
            !decl.isExtern &&
            resolvedRetTy.kind === "bool" &&
            resolvedOrigRetTy?.kind === "bool" &&
            probe.originalFn.ensures.length > 0
          ) {
            const origEnsKey = `__lsq_orig_ensures:${decl.name}`;
            const probeUsed = this.collectModuleScopeNames();
            for (const p of decl.params) {
              probeUsed.add(p.name);
              probeUsed.add(sanitizeBinderHint(p.name));
            }
            for (const id of this.needs.get(validKey) ?? []) {
              const mp = this.params.get(id);
              if (mp) probeUsed.add(mp.name);
            }
            const origEnsName = this.freshLocalName(`__lsq_orig_${decl.name}_ensures`, probeUsed);
            const origValidName = this.freshLocalName(`__lsq_orig_${decl.name}_valid`, probeUsed);
            const mutValidName = this.freshLocalName(`__lsq_mut_${decl.name}_valid`, probeUsed);
            const probeLocalOpts = { collisionStyle: "prefix-underscore" as const, avoid: probeUsed };

            const origDecl: CallableDecl = { ...decl, ensures: probe.originalFn.ensures };
            const origResHint = this.resultName(origDecl, origEnsKey);
            const origEnsCode = this.withDefScope(
              origEnsKey,
              decl.params,
              [{ sourceName: "\\result", binder: this.binders.create(origResHint, { ty: retTy, avoid: this.typeNames }) }],
              ({ allBinders }) =>
                renderPureDef({
                  name: origEnsName,
                  params: allBinders,
                  retTy: "bool",
                  clauses: this.lowerEnsuresClauses(probe.originalFn.ensures, decl.name, origEnsKey),
                  clauseJoiner: " and\n    ",
                }).code,
            );
            this.recordLocalCalls(decl.name, "ensures", probe.originalFn.ensures, origEnsKey);

            const boolDomQ = qCallGlobal("Set", [qBool(true), qBool(false)]);

            const origValidCode = this.withDefScope(
              origEnsKey,
              decl.params,
              [],
              ({ allBinders, paramBinders, modelBinders }) => {
                const rB = this.binders.create("_r", probeLocalOpts);
                const callArgs = [
                  ...this.modelArgExprs(origEnsKey, modelBinders),
                  ...paramBinders.map(qVar),
                  qVar(rB),
                ];
                return renderPureDef({
                  name: origValidName,
                  params: allBinders,
                  retTy: "Set[bool]",
                  clauses: [qMethod(boolDomQ, "filter", [qLambda([rB], qCallGlobal(origEnsName, callArgs))])],
                }).code;
              },
            );

            const mutValidCode = this.withDefScope(
              ensKey,
              decl.params,
              [],
              ({ allBinders, paramBinders, modelBinders }) => {
                const rB = this.binders.create("_r", probeLocalOpts);
                const callArgs = [
                  ...this.modelArgExprs(ensKey, modelBinders),
                  ...paramBinders.map(qVar),
                  qVar(rB),
                ];
                return renderPureDef({
                  name: mutValidName,
                  params: allBinders,
                  retTy: "Set[bool]",
                  clauses: [qMethod(boolDomQ, "filter", [qLambda([rB], qCallGlobal(ensKey, callArgs))])],
                }).code;
              },
            );

            const probeValidCode = this.withDefScope(
              validKey,
              decl.params,
              [],
              ({ allBinders, paramBinders, modelBinders }) => {
                const origB = this.binders.create("_orig", probeLocalOpts);
                const mutB = this.binders.create("_mut", probeLocalOpts);
                const origArgs = [...this.modelArgExprs(origEnsKey, modelBinders), ...paramBinders.map(qVar)];
                const mutArgs = [...this.modelArgExprs(ensKey, modelBinders), ...paramBinders.map(qVar)];
                const origCall = origArgs.length > 0 ? qCallGlobal(origValidName, origArgs) : qGlobal(origValidName);
                const mutCall = mutArgs.length > 0 ? qCallGlobal(mutValidName, mutArgs) : qGlobal(mutValidName);
                const argsExpr: QExpr =
                  paramBinders.length === 0
                    ? qStr("()")
                    : paramBinders.length === 1
                      ? qVar(paramBinders[0])
                      : qTuple(paramBinders.map(qVar));
                const debugTuple = qTuple(
                  [
                    qCallGlobal("q::debug", [qStr(`__LSQ_ORIG_${probe.tagToken}__`), qVar(origB)]),
                    qCallGlobal("q::debug", [qStr(`__LSQ_MUT_${probe.tagToken}__`), qVar(mutB)]),
                    qCallGlobal("q::debug", [qStr(`__LSQ_ARGS_${probe.tagToken}__`), argsExpr]),
                    qCallGlobal("q::debug", [qStr(`__LSQ_END_${probe.tagToken}__`), qBool(true)]),
                  ],
                  8,
                );
                const body = qBlock(
                  [
                    { binder: origB, value: origCall },
                    { binder: mutB, value: mutCall },
                  ],
                  qIf(
                    qBinop("!=", qVar(origB), qVar(mutB), false),
                    qField(debugTuple, "_2"),
                    qVar(mutB),
                    false,
                    6,
                  ),
                  4,
                );
                return renderPureDef({
                  name: validKey,
                  params: allBinders,
                  retTy: "Set[bool]",
                  clauses: [body],
                  inlineBody: true,
                }).code;
              },
            );

            out.push(origEnsCode);
            out.push("");
            out.push(origValidCode);
            out.push("");
            out.push(mutValidCode);
            out.push("");
            out.push(`  // Explain probe: compares original vs mutated ${decl.name}_valid answers`);
            out.push(probeValidCode);
            out.push("");
            this.emittedOracles.push(decl.name);
            this.emittedSymbols.push({ name: validKey, kind: "oracle" });
          } else {
            const validCode = this.withDefScope(
              validKey,
              decl.params,
              [],
              ({ allBinders, paramBinders, modelBinders }) => {
                const resDomQ = this.tryPlanResultDomain(decl, validKey);
                if (!resDomQ) return null;
                const rB = this.binders.create("_r");
                const callArgs = [
                  ...this.modelArgExprs(ensKey, modelBinders),
                  ...paramBinders.map(qVar),
                  qVar(rB),
                ];
                const ensCall = qCallGlobal(ensKey, callArgs);
                const filterBody = resolvedRetTy.kind === "nat"
                  ? qBinop("and", qBinop("<=", qInt("0"), qVar(rB)), ensCall, false)
                  : ensCall;
                return renderPureDef({
                  name: validKey,
                  params: allBinders,
                  retTy: `Set[${retTy}]`,
                  clauses: [qMethod(resDomQ, "filter", [qLambda([rB], filterBody)])],
                }).code;
              },
            );
            if (validCode !== null) {
              out.push(`  // Nondeterministic oracle: ALL return values permitted by ${decl.name}'s LemmaScript contract`);
              out.push(validCode);
              out.push("");
              this.emittedOracles.push(decl.name);
              this.emittedSymbols.push({ name: validKey, kind: "oracle" });
            }
          }
        } catch (err) {
          const msg = err instanceof Error ? err.message : String(err);
          this.diagnostics.push({ severity: "error", fn: decl.name, section: "ensures", message: msg });
          out.push(`  // Note: ${decl.name}_ensures omitted (${msg})`);
          out.push("");
        }
      }

      if (wantsCandidates && decl.fn) {
        try {
          out.push(...this.emitCandidateHelpers(decl.fn, retTy, ensuresEmitted));
        } catch (err) {
          const msg = err instanceof Error ? err.message : String(err);
          this.diagnostics.push({ severity: "error", fn: decl.name, section: "candidates", message: msg });
          out.push(`  // Note: ${decl.name}_candidates omitted (${msg})`);
          out.push("");
        }
      }
    }

    if (this.emittedCandidates.length > 0) {
      const byName = new Map<string, { name: string; kind: string }[]>();
      for (const sym of this.emittedSymbols) {
        const list = byName.get(sym.name) ?? [];
        list.push(sym);
        byName.set(sym.name, list);
      }
      for (const fnName of this.emittedCandidates) {
        for (const generatedName of [`${fnName}_universe`, `${fnName}_candidates`]) {
          const entries = byName.get(generatedName) ?? [];
          if (entries.length > 1) {
            const others = entries.filter(e => e.kind !== "candidate helper");
            const otherDesc = others.length > 0 ? others.map(o => o.kind).join(", ") : "another emitted declaration";
            this.diagnostics.push({
              severity: "error",
              fn: fnName,
              section: "candidates",
              message: `Generated helper '${generatedName}' collides with existing ${otherDesc} in module`,
            });
          }
        }
      }
    }

    const reportedMissing = new Set<string>();
    for (const ref of this.emittedRefs) {
      if (ref.targetKind !== "fn") continue;
      if (!this.emittedPureFns.has(ref.callee) && !this.params.has(ref.callee)) {
        const key = `${ref.fn}:${ref.section}:${ref.callee}`;
        if (reportedMissing.has(key)) continue;
        reportedMissing.add(key);
        const decl = this.callableDecls.get(ref.callee);
        const msg =
          decl && !decl.isExtern && decl.fn?.isPure === false
            ? `Contract references impure local function '${ref.callee}', which cannot be modeled as a pure Quint interpretation`
            : `Contract references local function '${ref.callee}', which has no non-recursive Quint lowering`;
        this.diagnostics.push({
          severity: "error",
          fn: ref.fn,
          section: ref.section,
          message: msg,
        });
      }
    }

    return out;
  }

  emit(sourceName: string): QuintEmitResult & { meta: QuintEmitMetadata } {
    const base = path.basename(sourceName, ".ts");
    const modName = this.options.moduleName ?? `${sanitizeIdent(base)}_contracts`;
    this.planParameters();
    this.initArithHelperNames();
    const typeLines = this.emitTypeDecls();
    const fnLines = this.emitFunctions();
    const arithLines = this.emitArithHelpers();
    const lines: string[] = [
      `// Generated by lemmascript-quint from ${sourceName}`,
      `// Regenerate with: lemmascript-quint emit ${sourceName}`,
      `module ${modName} {`,
      "",
      ...typeLines,
      ...arithLines,
      ...fnLines,
      "}",
      "",
    ];
    const publicParameters: Record<string, string[]> = {};
    for (const [key, ids] of this.needs) {
      if (!key.startsWith("__lsq_orig_ensures:")) {
        publicParameters[key] = ids;
      }
    }
    const emitted: QuintEmitResult["emitted"] = {
      types: [...this.emittedTypes],
      helpers: [...this.emittedPureFns],
      requires: [...this.emittedRequires],
      ensures: [...this.emittedEnsures],
      oracles: [...this.emittedOracles],
      parameters: publicParameters,
    };
    if (this.emittedCandidates.length > 0) {
      emitted.candidates = [...this.emittedCandidates];
    }
    const helperCalls = new Map<string, string[]>();
    for (const [fnName, callees] of this.helperCalls.entries()) {
      helperCalls.set(fnName, [...callees]);
    }
    return {
      code: lines.join("\n"),
      moduleName: modName,
      diagnostics: [...this.diagnostics],
      emitted,
      meta: {
        candidateUniverses: new Map(this.candidateUniverses),
        helperDefinitions: new Map(this.helperDefinitions),
        helperCalls,
      },
    };
  }
}

export function emitQuintWithMetadata(
  mod: QuintInputModule,
  sourceName: string,
  options: InternalQuintEmitOptions = {},
): QuintEmitResult & { meta: QuintEmitMetadata } {
  return new QuintEmitter(mod, options).emit(sourceName);
}

export function emitQuint(
  mod: QuintInputModule,
  sourceName: string,
  options: QuintEmitOptions = {},
): QuintEmitResult {
  const { meta: _meta, ...result } = emitQuintWithMetadata(mod, sourceName, options);
  return result;
}

export function emitQuintFile(
  mod: QuintInputModule,
  sourceName: string,
  optionsOrModuleName?: string | QuintEmitOptions,
): string {
  const options: QuintEmitOptions = typeof optionsOrModuleName === "string"
    ? { moduleName: optionsOrModuleName }
    : (optionsOrModuleName ?? {});
  const result = emitQuint(mod, sourceName, options);
  const strict = options.strict !== false;
  if (strict && result.diagnostics.some(d => d.severity === "error")) {
    throw new QuintEmitError(sourceName, result.diagnostics);
  }
  return result.code;
}
