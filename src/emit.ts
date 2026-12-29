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
  BinderFactory,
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

interface ExtractedDomain {
  domain: QExpr;
  extra: TExpr[];
  domExprs: TExpr[];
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

  private tryEmitDiscriminantTest(e: Extract<TExpr, { kind: "binop" }>): QExpr | null {
    if (e.op !== "===" && e.op !== "==" && e.op !== "!==" && e.op !== "!=") return null;
    const check = (lhs: TExpr, rhs: TExpr): QExpr | null => {
      if (lhs.kind === "field" && rhs.kind === "str") {
        const obj = lhs.obj as TExpr;
        if (obj.ty?.kind === "user") {
          const meta = this.unions.get(obj.ty.name);
          if (meta && lhs.field === meta.discriminant && meta.variantByName.has(rhs.value as string)) {
            const call = qCallGlobal(
              `${meta.decl.name}_is_${sanitizeIdent(rhs.value as string)}`,
              [this.emitExpr(obj)],
            );
            return e.op === "===" || e.op === "==" ? call : qUnop("not", call);
          }
        }
      }
      return null;
    };
    return check(e.left, e.right) ?? check(e.right, e.left);
  }

  private splitAnd(e: TExpr): TExpr[] {
    if (e.kind === "binop" && e.op === "&&") {
      return [...this.splitAnd(e.left as TExpr), ...this.splitAnd(e.right as TExpr)];
    }
    return [e];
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

  private exprMentionsAny(e: TExpr, vars: Set<string>): boolean {
    for (const v of vars) {
      if (this.mentionsVar(e, v)) return true;
    }
    return false;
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

  private combineAnd(parts: (QExpr | null | undefined)[]): QExpr | null {
    const filtered = parts.filter((p): p is QExpr => Boolean(p));
    if (filtered.length === 0) return null;
    if (filtered.length === 1) return filtered[0];
    return qJoin(" and ", filtered, true);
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

  private precedingMayGuardDomain(conjuncts: TExpr[], targetIdx: number, v: string): boolean {
    if (targetIdx === 0) return false;
    if (targetIdx === 1 && this.isTotalOneSidedIntBound(conjuncts[0], v)) return false;
    return true;
  }

  private extractIntDomain(v: string, guard: TExpr): ExtractedDomain | null {
    if (guard.kind === "binop" && guard.op === "||") {
      const d1 = this.extractIntDomain(v, guard.left as TExpr);
      const d2 = this.extractIntDomain(v, guard.right as TExpr);
      if (d1 && d2) {
        // Never hoist a potentially partial domain expression out of a disjunction
        // branch where the other branch or a local conjunct may guard its preconditions.
        if (!d1.domExprs.every(e => this.isTotalExpr(e)) || !d2.domExprs.every(e => this.isTotalExpr(e))) {
          return null;
        }
        const extra = (d1.extra.length === 0 && d2.extra.length === 0) ? [] : [guard];
        return {
          domain: qMethod(d1.domain, "union", [d2.domain]),
          extra,
          domExprs: [...d1.domExprs, ...d2.domExprs],
        };
      }
      return null;
    }

    const conjuncts = this.splitAnd(guard);
    let lo: QExpr | null = null;
    let loExpr: TExpr | null = null;
    let loDomExprs: TExpr[] = [];
    let hi: QExpr | null = null;
    let hiExpr: TExpr | null = null;
    let hiDomExprs: TExpr[] = [];
    let hiLenObj: QExpr | null = null;
    let eqRhs: TExpr | null = null;
    let eqExpr: TExpr | null = null;

    const arrayLengthOwner = (expr: TExpr): QExpr | null => {
      if (expr.kind === "field" && expr.field === "length" && (expr.obj as TExpr).ty?.kind === "array") {
        return this.emitExpr(expr.obj as TExpr);
      }
      return null;
    };

    const canHoistAt = (idx: number, exprs: TExpr[]): boolean =>
      exprs.every(e => this.isTotalExpr(e)) || !this.precedingMayGuardDomain(conjuncts, idx, v);

    for (let idx = 0; idx < conjuncts.length; idx++) {
      const c = conjuncts[idx];
      if (c.kind === "binop") {
        const left = c.left as TExpr;
        const right = c.right as TExpr;
        const op = c.op as string;
        if ((op === "===" || op === "==") && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (canHoistAt(idx, [right])) {
            eqRhs = right;
            eqExpr = c;
            break;
          }
        } else if ((op === "===" || op === "==") && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (canHoistAt(idx, [left])) {
            eqRhs = left;
            eqExpr = c;
            break;
          }
        } else if (op === "<=" && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (lo === null && canHoistAt(idx, [left])) { lo = this.emitExpr(left); loExpr = c; loDomExprs = [left]; }
        } else if (op === "<" && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (lo === null && canHoistAt(idx, [left])) { lo = qBinop("+", this.emitExpr(left), qInt("1")); loExpr = c; loDomExprs = [left]; }
        } else if (op === ">=" && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (lo === null && canHoistAt(idx, [right])) { lo = this.emitExpr(right); loExpr = c; loDomExprs = [right]; }
        } else if (op === ">" && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (lo === null && canHoistAt(idx, [right])) { lo = qBinop("+", this.emitExpr(right), qInt("1")); loExpr = c; loDomExprs = [right]; }
        } else if (op === "<" && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (hi === null && canHoistAt(idx, [right])) {
            hi = qBinop("-", this.emitExpr(right), qInt("1"));
            hiExpr = c;
            hiDomExprs = [right];
            hiLenObj = arrayLengthOwner(right);
          }
        } else if (op === "<=" && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (hi === null && canHoistAt(idx, [right])) { hi = this.emitExpr(right); hiExpr = c; hiDomExprs = [right]; }
        } else if (op === ">" && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (hi === null && canHoistAt(idx, [left])) {
            hi = qBinop("-", this.emitExpr(left), qInt("1"));
            hiExpr = c;
            hiDomExprs = [left];
            hiLenObj = arrayLengthOwner(left);
          }
        } else if (op === ">=" && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (hi === null && canHoistAt(idx, [left])) { hi = this.emitExpr(left); hiExpr = c; hiDomExprs = [left]; }
        } else if ((op === "<=" || op === "<") && left.kind === "binop" && left.op === "+" && !this.mentionsVar(right, v)) {
          const ll = left.left as TExpr;
          const lr = left.right as TExpr;
          let offset: TExpr | null = null;
          if (this.isVarNamed(ll, v) && !this.mentionsVar(lr, v)) offset = lr;
          else if (this.isVarNamed(lr, v) && !this.mentionsVar(ll, v)) offset = ll;
          if (offset && hi === null && canHoistAt(idx, [right, offset])) {
            const base = qBinop("-", this.emitExpr(right), this.emitExpr(offset));
            hi = op === "<=" ? base : qBinop("-", base, qInt("1"));
            hiExpr = c;
            hiDomExprs = [right, offset];
          }
        }
        // Stop as soon as a complete [lo, hi] range is established so later
        // conjuncts (e.g. `i === lastIndex(xs)`) are never hoisted ahead of it.
        if (lo !== null && hi !== null) break;
      }
    }

    if (eqRhs !== null) {
      const preserved = conjuncts.filter(x => x !== eqExpr);
      return { domain: qCallGlobal("Set", [this.emitExpr(eqRhs)]), extra: preserved, domExprs: [eqRhs] };
    }
    if (lo !== null && hi !== null) {
      const extra = conjuncts.filter(x => x !== loExpr && x !== hiExpr);
      const domExprs = [...loDomExprs, ...hiDomExprs];
      if (lo.kind === "int" && lo.value === "0" && hiLenObj !== null) {
        return { domain: qMethod(hiLenObj, "indices", []), extra, domExprs };
      }
      return { domain: qMethod(lo, "to", [hi]), extra, domExprs };
    }
    return null;
  }

  private extractCollectionDomain(v: string, guard: TExpr): ExtractedDomain | null {
    const conjuncts = this.splitAnd(guard);
    let domain: QExpr | null = null;
    let domExpr: TExpr | null = null;
    const extra: TExpr[] = [];

    const arrayToSet = (arrQ: QExpr): QExpr => {
      const sB = this.binders.create("_s");
      const elB = this.binders.create("_el");
      return qMethod(arrQ, "foldl", [
        qCallGlobal("Set", []),
        qLambda([sB, elB], qMethod(qVar(sB), "union", [qCallGlobal("Set", [qVar(elB)])])),
      ]);
    };

    for (let idx = 0; idx < conjuncts.length; idx++) {
      const c = conjuncts[idx];
      if (domain === null && c.kind === "binop" && c.op === "in") {
        const left = c.left as TExpr;
        const right = c.right as TExpr;
        if (
          this.isVarNamed(left, v) &&
          !this.mentionsVar(right, v) &&
          (idx === 0 || this.isTotalExpr(right))
        ) {
          const rQ = this.emitExpr(right);
          if (right.ty?.kind === "set") {
            domain = rQ;
            domExpr = right;
            continue;
          }
          if (right.ty?.kind === "map") {
            domain = qMethod(rQ, "keys", []);
            domExpr = right;
            continue;
          }
          if (right.ty?.kind === "array") {
            domain = arrayToSet(rQ);
            domExpr = right;
            continue;
          }
        }
      }
      if (domain === null && c.kind === "call") {
        const bid = (c as { builtinId?: string }).builtinId;
        const fnE = c.fn as TExpr;
        const args = c.args as TExpr[];
        if (
          (bid === "set.has" || bid === "map.has" || bid === "array.includes") &&
          fnE.kind === "field" &&
          args.length === 1 &&
          this.isVarNamed(args[0], v) &&
          !this.mentionsVar(fnE.obj as TExpr, v) &&
          (idx === 0 || this.isTotalExpr(fnE.obj as TExpr))
        ) {
          const obj = fnE.obj as TExpr;
          const objQ = this.emitExpr(obj);
          if (bid === "set.has") {
            domain = objQ;
            domExpr = obj;
            continue;
          }
          if (bid === "map.has") {
            domain = qMethod(objQ, "keys", []);
            domExpr = obj;
            continue;
          }
          if (bid === "array.includes") {
            domain = arrayToSet(objQ);
            domExpr = obj;
            continue;
          }
        }
      }
      extra.push(c);
    }

    if (domain !== null) {
      return { domain, extra, domExprs: domExpr ? [domExpr] : [] };
    }
    return null;
  }

  private isTotalExpr(e: TExpr): boolean {
    switch (e.kind) {
      case "var":
      case "num":
      case "bigint":
      case "bool":
      case "str":
        return true;
      case "unop":
        return this.isTotalExpr(e.expr as TExpr);
      case "binop":
        return e.op !== "/" && e.op !== "%" && this.isTotalExpr(e.left as TExpr) && this.isTotalExpr(e.right as TExpr);
      case "field":
        return this.isTotalExpr(e.obj as TExpr);
      case "conditional":
        return this.isTotalExpr(e.cond as TExpr) && this.isTotalExpr(e.then as TExpr) && this.isTotalExpr(e.else as TExpr);
      default:
        return false;
    }
  }

  private isTotalOneSidedIntBound(p: TExpr, v: string): boolean {
    if (p.kind !== "binop") return false;
    const op = p.op as string;
    if (op !== "<" && op !== "<=" && op !== ">" && op !== ">=") return false;
    const left = p.left as TExpr;
    const right = p.right as TExpr;
    return (
      (this.isVarNamed(left, v) && !this.mentionsVar(right, v) && this.isTotalExpr(right)) ||
      (this.isVarNamed(right, v) && !this.mentionsVar(left, v) && this.isTotalExpr(left))
    );
  }

  // A leading condition independent of the binder guards construction of the
  // domain itself. Also allow factoring past a single total one-sided bound
  // (e.g. `0 <= i && xs.length > 0 && i === lastIndex(xs)`). Share this rewrite
  // between emission and definedness checks.
  private factorQuantifierGuard(e: TExpr): TExpr | null {
    if (e.kind !== "forall" && e.kind !== "exists") return null;
    const v = e.var as string;
    const body = e.body as TExpr;
    let guard = body;
    if (e.kind === "forall") {
      if (body.kind !== "binop" || body.op !== "==>") return null;
      guard = body.left as TExpr;
    }
    const parts = this.splitAnd(guard);
    const firstUse = parts.findIndex(p => this.mentionsVar(p, v));
    const and = (left: TExpr, right: TExpr): TExpr =>
      ({ kind: "binop", op: "&&", left, right, ty: { kind: "bool" } });
    let prefixParts: TExpr[];
    let restParts: TExpr[];
    if (firstUse > 0) {
      prefixParts = parts.slice(0, firstUse);
      restParts = parts.slice(firstUse);
    } else if (firstUse === 0 && parts.length >= 3 && this.isTotalOneSidedIntBound(parts[0], v)) {
      const nextUse = parts.findIndex((p, idx) => idx > 0 && this.mentionsVar(p, v));
      if (nextUse <= 1) return null;
      prefixParts = parts.slice(1, nextUse);
      restParts = [parts[0], ...parts.slice(nextUse)];
    } else {
      return null;
    }
    const prefix = prefixParts.reduce(and);
    const rest = restParts.reduce(and);
    const inner = e.kind === "forall" ? { ...body, left: rest } : rest;
    return {
      kind: "binop",
      op: e.kind === "forall" ? "==>" : "&&",
      left: prefix,
      right: { ...e, body: inner },
      ty: { kind: "bool" },
    };
  }

  private quantifierDomain(v: string, guard: TExpr, ty: Ty): ExtractedDomain | null {
    const dom = this.extractIntDomain(v, guard) ?? this.extractCollectionDomain(v, guard);
    if (!dom || ty?.kind !== "nat") return dom;
    // Quint represents `nat` as `int`; restrict discovered domains to `>= 0`
    // using a hygienic binder shared by both emission and definedness checks.
    const natB = this.binders.create("_nat");
    return {
      ...dom,
      domain: qMethod(dom.domain, "filter", [qLambda([natB], qBinop(">=", qVar(natB), qInt("0"), false))]),
    };
  }

  private emitQuantifier(kind: "forall" | "exists", v: string, body: TExpr, ty: Ty): QExpr {
    const qBinder = this.binders.create(v);
    if (kind === "forall" && body.kind === "binop" && body.op === "==>") {
      const dom = this.quantifierDomain(v, body.left as TExpr, ty);
      if (dom) {
        const rhs = this.withScope({ [v]: qBinder }, () => {
          const concl = this.emitExpr(body.right as TExpr);
          if (dom.extra.length === 0) return concl;
          const extraCond = qJoin(" and ", dom.extra.map(x => qParen(this.emitExpr(x))), true);
          return qBinop("implies", extraCond, qParen(concl));
        });
        return qMethod(dom.domain, "forall", [qLambda([qBinder], rhs)]);
      }
    }
    if (kind === "exists") {
      const dom = this.quantifierDomain(v, body, ty);
      if (dom) {
        const pred = this.withScope({ [v]: qBinder }, () => {
          if (dom.extra.length === 0) return qBool(true);
          return qJoin(" and ", dom.extra.map(x => qParen(this.emitExpr(x))), false);
        });
        return qMethod(dom.domain, "exists", [qLambda([qBinder], pred)]);
      }
    }
    throw new Error(`Cannot lower quantifier '${kind}(${v}, ...)' to a safe finite Quint domain`);
  }

  private emitExpr(e: TExpr): QExpr {
    if (e.ty?.kind === "real") {
      throw new Error("Real-valued expression is not supported in Quint contracts (Quint only supports exact integers)");
    }
    switch (e.kind) {
      case "var":
        return this.emitVar(e.name as string);
      case "num":
        if (!Number.isInteger(e.value)) {
          throw new Error(`Non-integer numeric literal '${e.value}' is not supported in Quint contracts`);
        }
        return qInt(String(e.value));
      case "bigint":
        return qInt(String(e.value));
      case "bool":
        return qBool(Boolean(e.value));
      case "str":
        return qStr(String(e.value));
      case "unop": {
        const inner = this.emitExpr(e.expr as TExpr);
        if (e.op === "!") return qUnop("not", inner);
        if (e.op === "-") return qUnop("-", inner);
        if (e.op === "+") return inner;
        throw new Error(`Unsupported unary operator '${e.op}' in Quint contract emitter`);
      }
      case "binop": {
        const disc = this.tryEmitDiscriminantTest(e as Extract<TExpr, { kind: "binop" }>);
        if (disc !== null) return disc;
        if (e.op === "in") {
          const left = e.left as TExpr;
          const right = e.right as TExpr;
          const l = this.emitExpr(left);
          const r = this.emitExpr(right);
          if (right.ty?.kind === "set") return qMethod(l, "in", [r]);
          if (right.ty?.kind === "map") return qMethod(l, "in", [qMethod(r, "keys", [])]);
          if (right.ty?.kind === "array") {
            const idxB = this.binders.create("_idx");
            return qMethod(qMethod(r, "indices", []), "exists", [
              qLambda([idxB], qBinop("==", qIndex(r, qVar(idxB)), l)),
            ]);
          }
          throw new Error(`Unsupported 'in' target type '${right.ty?.kind}' in Quint contract emitter`);
        }
        const op = Object.hasOwn(QUINT_BINOPS, e.op as string) ? QUINT_BINOPS[e.op as string] : undefined;
        if (!op) {
          throw new Error(`Unsupported binary operator '${e.op}' in Quint contract emitter`);
        }
        return qBinop(op, this.emitExpr(e.left as TExpr), this.emitExpr(e.right as TExpr));
      }
      case "conditional":
        return qIf(
          this.emitExpr(e.cond as TExpr),
          this.emitExpr(e.then as TExpr),
          this.emitExpr(e.else as TExpr),
        );
      case "index":
        return qIndex(this.emitExpr(e.obj as TExpr), this.emitExpr(e.idx as TExpr));
      case "field": {
        const obj = e.obj as TExpr;
        const field = e.field as string;
        const objQ = this.emitExpr(obj);
        if (field === "length" && obj.ty?.kind === "array") return qMethod(objQ, "length", []);
        if (field === "size" && obj.ty?.kind === "set") return qMethod(objQ, "size", []);
        if (field === "size" && obj.ty?.kind === "map") return qMethod(qMethod(objQ, "keys", []), "size", []);
        if (obj.ty?.kind === "user") {
          const meta = this.unions.get(obj.ty.name);
          if (meta && meta.fieldOwners.has(field)) {
            return qCallGlobal(`${meta.decl.name}_${sanitizeIdent(field)}`, [objQ]);
          }
        }
        return qField(objQ, field);
      }
      case "call": {
        const bid = (e as { builtinId?: string }).builtinId;
        const fnE = e.fn as TExpr;
        const rawArgs = e.args as TExpr[];
        if (fnE.kind === "field") {
          const obj = fnE.obj as TExpr;
          const objQ = this.emitExpr(obj);
          const method = fnE.field as string;
          if ((bid === "set.has" || (obj.ty?.kind === "set" && method === "has")) && rawArgs.length === 1) {
            return qMethod(qParen(this.emitExpr(rawArgs[0])), "in", [objQ]);
          }
          if ((bid === "map.has" || (obj.ty?.kind === "map" && method === "has")) && rawArgs.length === 1) {
            return qMethod(qParen(this.emitExpr(rawArgs[0])), "in", [qMethod(objQ, "keys", [])]);
          }
          if ((bid === "map.get" || (obj.ty?.kind === "map" && method === "get")) && rawArgs.length === 1) {
            return qMethod(objQ, "get", [this.emitExpr(rawArgs[0])]);
          }
          if ((bid === "map.keys" || (obj.ty?.kind === "map" && method === "keys")) && rawArgs.length === 0) {
            return qMethod(objQ, "keys", []);
          }
          if ((bid === "array.includes" || (obj.ty?.kind === "array" && method === "includes")) && rawArgs.length === 1) {
            const needle = this.emitExpr(rawArgs[0]);
            const idxB = this.binders.create("_idx");
            return qMethod(qMethod(objQ, "indices", []), "exists", [
              qLambda([idxB], qBinop("==", qIndex(objQ, qVar(idxB)), needle)),
            ]);
          }
        }
        const args = rawArgs.map(a => this.emitExpr(a));
        if (fnE.kind === "var") {
          const name = String(fnE.name);
          if (this.foldCalls && this.callableDecls.has(name)) {
            this.foldCalls.add(name);
          }
          return this.emitCall(name, args);
        }
        return qCallExpr(this.emitExpr(fnE), args);
      }
      case "checkedUnwrap":
        return this.emitExpr(e.expr as TExpr);
      case "arrayLiteral":
        return qList((e.elems as TExpr[]).map(x => this.emitExpr(x)));
      case "record": {
        const fields = e.fields as { name: string; value: TExpr }[];
        if (e.ty?.kind === "user") {
          const meta = this.unions.get(e.ty.name);
          if (meta) {
            const discField = fields.find(f => f.name === meta.discriminant);
            if (discField && discField.value.kind === "str") {
              const ctor = meta.ctorName.get(discField.value.value as string);
              if (ctor) {
                const rest = fields.filter(f => f.name !== meta.discriminant);
                if (rest.length === 0) return qGlobal(ctor);
                return qCallGlobal(ctor, [
                  qRecord(rest.map(f => ({ name: f.name, value: this.emitExpr(f.value) }))),
                ]);
              }
            }
          }
        }
        if (e.spread) {
          const baseQ = this.emitExpr(e.spread as TExpr);
          if (fields.length === 0) return baseQ;
          return qRecord(
            fields.map(f => ({ name: f.name, value: this.emitExpr(f.value) })),
            baseQ,
          );
        }
        return qRecord(fields.map(f => ({ name: f.name, value: this.emitExpr(f.value) })));
      }
      case "forall":
      case "exists": {
        const factored = this.factorQuantifierGuard(e);
        if (factored) return this.emitExpr(factored);
        return this.emitQuantifier(e.kind, e.var as string, e.body as TExpr, e.varTy as Ty);
      }
      default:
        throw new Error(`Unsupported expression kind in Quint contract emitter: ${e.kind}`);
    }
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
      return qMethod(qCallGlobal("range", [qInt("0"), this.emitVar(nName)]), "foldl", [
        qList([]),
        qLambda([accB, iB], qMethod(qVar(accB), "append", [this.emitExpr(elem)])),
      ]);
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
   * Short-circuit well-formedness guard for candidate-dependent partial operations
   * inside an enumerated `ensures` clause (partial callees, array indexing, map lookup,
   * integer division/modulo). Tracks both data dependence (`tracked`) and control
   * dependence (`controlDep`) on `\result`, leaving unconditional input-only
   * subexpressions untouched.
   */
  private candidateGuard(
    e: TExpr,
    tracked: Set<string>,
    controlDep: boolean,
    fnName: string,
    callerKey: string,
  ): QExpr | null {
    if (!controlDep && !this.exprMentionsAny(e, tracked)) return null;

    switch (e.kind) {
      case "var":
      case "num":
      case "bigint":
      case "bool":
      case "str":
      case "havoc":
        return null;

      case "unop":
      case "checkedUnwrap":
        return this.candidateGuard(e.expr as TExpr, tracked, controlDep, fnName, callerKey);

      case "field":
        return this.candidateGuard(e.obj as TExpr, tracked, controlDep, fnName, callerKey);

      case "index": {
        const obj = e.obj as TExpr;
        const idx = e.idx as TExpr;
        const wfObj = this.candidateGuard(obj, tracked, controlDep, fnName, callerKey);
        const wfIdx = this.candidateGuard(idx, tracked, controlDep, fnName, callerKey);
        const boundsGuard =
          obj.ty?.kind === "array" &&
          (controlDep || this.exprMentionsAny(obj, tracked) || this.exprMentionsAny(idx, tracked))
            ? qBinop(
                "and",
                qBinop("<=", qInt("0"), this.emitExpr(idx)),
                qBinop("<", this.emitExpr(idx), qMethod(this.emitExpr(obj), "length", [])),
              )
            : null;
        return this.combineAnd([wfObj, wfIdx, boundsGuard]);
      }

      case "binop": {
        const left = e.left as TExpr;
        const right = e.right as TExpr;
        const op = e.op as string;
        const wfL = this.candidateGuard(left, tracked, controlDep, fnName, callerKey);
        if (op === "&&" || op === "==>" || op === "||") {
          const rControlDep = controlDep || this.exprMentionsAny(left, tracked);
          const wfR = this.candidateGuard(right, tracked, rControlDep, fnName, callerKey);
          if (!wfR) return wfL;
          const joiner = op === "||" ? "or" : "implies";
          return this.combineAnd([wfL, qBinop(joiner, this.emitExpr(left), wfR)]);
        }
        const wfR = this.candidateGuard(right, tracked, controlDep, fnName, callerKey);
        if (op === "/" || op === "%") {
          const divGuard =
            controlDep || this.exprMentionsAny(right, tracked)
              ? qBinop("!=", this.emitExpr(right), qInt("0"))
              : null;
          return this.combineAnd([wfL, wfR, divGuard]);
        }
        return this.combineAnd([wfL, wfR]);
      }

      case "conditional": {
        const cond = e.cond as TExpr;
        const thenE = e.then as TExpr;
        const elseE = e.else as TExpr;
        const wfC = this.candidateGuard(cond, tracked, controlDep, fnName, callerKey);
        const branchControlDep = controlDep || this.exprMentionsAny(cond, tracked);
        const wfT = this.candidateGuard(thenE, tracked, branchControlDep, fnName, callerKey);
        const wfE = this.candidateGuard(elseE, tracked, branchControlDep, fnName, callerKey);
        if (!wfT && !wfE) return wfC;
        return this.combineAnd([wfC, qIf(this.emitExpr(cond), wfT ?? qBool(true), wfE ?? qBool(true))]);
      }

      case "arrayLiteral":
        return this.combineAnd((e.elems as TExpr[]).map(x => this.candidateGuard(x, tracked, controlDep, fnName, callerKey)));

      case "record":
        return this.combineAnd([
          e.spread ? this.candidateGuard(e.spread as TExpr, tracked, controlDep, fnName, callerKey) : null,
          ...(e.fields as { name: string; value: TExpr }[]).map(f =>
            this.candidateGuard(f.value, tracked, controlDep, fnName, callerKey),
          ),
        ]);

      case "call": {
        const bid = (e as { builtinId?: string }).builtinId;
        const fnE = e.fn as TExpr;
        const rawArgs = e.args as TExpr[];
        if (fnE.kind === "field") {
          const obj = fnE.obj as TExpr;
          const method = fnE.field as string;
          const wfObj = this.candidateGuard(obj, tracked, controlDep, fnName, callerKey);
          const wfArgs = rawArgs.map(a => this.candidateGuard(a, tracked, controlDep, fnName, callerKey));
          let keyGuard: QExpr | null = null;
          if (
            (bid === "map.get" || (obj.ty?.kind === "map" && method === "get")) &&
            rawArgs.length === 1 &&
            (controlDep || this.exprMentionsAny(obj, tracked) || this.exprMentionsAny(rawArgs[0], tracked))
          ) {
            keyGuard = qMethod(qParen(this.emitExpr(rawArgs[0])), "in", [qMethod(this.emitExpr(obj), "keys", [])]);
          }
          return this.combineAnd([wfObj, ...wfArgs, keyGuard]);
        }
        if (fnE.kind === "var") {
          const name = String(fnE.name);
          const wfArgs = rawArgs.map(a => this.candidateGuard(a, tracked, controlDep, fnName, callerKey));
          const callee = this.callableDecls.get(name);
          const hasRequires =
            callee &&
            callee.requires.length > 0 &&
            (this.isScanPass || this.availableRequires.has(name));
          if (hasRequires && (controlDep || rawArgs.some(a => this.exprMentionsAny(a, tracked)))) {
            this.emittedRefs.push({
              fn: fnName,
              section: "ensures",
              callerKey,
              callee: name,
              targetKind: "requires",
            });
            const reqKey = `${name}_requires`;
            const reqArgs = [...this.modelArgExprs(reqKey), ...rawArgs.map(a => this.emitExpr(a))];
            const reqGuard = reqArgs.length > 0 ? qCallGlobal(reqKey, reqArgs) : qGlobal(reqKey);
            return this.combineAnd([...wfArgs, reqGuard]);
          }
          return this.combineAnd(wfArgs);
        }
        return this.combineAnd([
          this.candidateGuard(fnE, tracked, controlDep, fnName, callerKey),
          ...rawArgs.map(a => this.candidateGuard(a, tracked, controlDep, fnName, callerKey)),
        ]);
      }

      case "forall":
      case "exists": {
        const factored = this.factorQuantifierGuard(e);
        if (factored) return this.candidateGuard(factored, tracked, controlDep, fnName, callerKey);
        const v = e.var as string;
        const qBinder = this.binders.create(v);
        const body = e.body as TExpr;
        let guard: TExpr;
        let concl: TExpr | null = null;
        if (e.kind === "forall") {
          if (body.kind !== "binop" || body.op !== "==>") return null;
          guard = body.left as TExpr;
          concl = body.right as TExpr;
        } else {
          guard = body;
        }
        const dom = this.quantifierDomain(v, guard, e.varTy as Ty);
        if (!dom) return null;
        const domWf = this.combineAnd(dom.domExprs.map(de => this.candidateGuard(de, tracked, controlDep, fnName, callerKey)));
        const domMentionsTracked = dom.domExprs.some(de => this.exprMentionsAny(de, tracked));
        const innerWf = this.withScope({ [v]: qBinder }, () => {
          const extraTracked = new Set(tracked);
          if (domMentionsTracked) extraTracked.add(v);
          else extraTracked.delete(v);
          let curControlDep = controlDep || domMentionsTracked;
          const parts: (QExpr | null)[] = [];
          const seenExtra: QExpr[] = [];
          for (const ex of dom.extra) {
            const wfEx = this.candidateGuard(ex, extraTracked, curControlDep, fnName, callerKey);
            if (wfEx) {
              parts.push(
                seenExtra.length > 0
                  ? qBinop("implies", qJoin(" and ", seenExtra, true), wfEx)
                  : wfEx,
              );
            }
            seenExtra.push(this.emitExpr(ex));
            if (this.exprMentionsAny(ex, extraTracked)) {
              extraTracked.add(v);
              curControlDep = true;
            }
          }
          if (concl) {
            const wfConcl = this.candidateGuard(concl, extraTracked, curControlDep, fnName, callerKey);
            if (wfConcl) {
              parts.push(
                seenExtra.length > 0
                  ? qBinop("implies", qJoin(" and ", seenExtra, true), wfConcl)
                  : wfConcl,
              );
            }
          }
          return this.combineAnd(parts);
        });
        const quantWf = innerWf ? qMethod(dom.domain, "forall", [qLambda([qBinder], innerWf)]) : null;
        return this.combineAnd([domWf, quantWf]);
      }

      default:
        return null;
    }
  }

  private emitEnsuresClause(e: TExpr, guardCandidates: boolean, fnName: string, callerKey: string): QExpr {
    const body = qParen(this.emitExpr(e));
    if (!guardCandidates) return body;
    const wf = this.candidateGuard(e, new Set(["\\result"]), false, fnName, callerKey);
    return wf ? qBinop("and", wf, body) : body;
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

  private extractResultDomain(decl: CallableDecl): QExpr | null {
    if (decl.returnTy.kind === "bool") return qCallGlobal("Set", [qBool(true), qBool(false)]);
    if (decl.returnTy.kind !== "int" && decl.returnTy.kind !== "nat") return null;
    let fallback: QExpr | null = null;
    for (const ens of decl.ensures) {
      const dom = this.extractIntDomain("\\result", ens);
      if (dom) {
        if (dom.extra.length === 0) return dom.domain;
        if (fallback === null) fallback = dom.domain;
      }
    }
    if (fallback !== null) return fallback;
    if (decl.ensures.length > 1) {
      const combined = decl.ensures.reduce((acc, e): TExpr => ({
        kind: "binop",
        op: "&&",
        left: acc,
        right: e,
        ty: { kind: "bool" },
      }));
      const dom = this.extractIntDomain("\\result", combined);
      if (dom) return dom.domain;
    }
    return null;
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
      const ensDeps = this.needs.get(`${id}_ensures`) ?? [];
      const origDeps = this.options.explainProbe?.fnName === id
        ? (this.needs.get(`__lsq_orig_ensures:${id}`) ?? [])
        : [];
      const merged = [...new Set([...ensDeps, ...origDeps])].sort();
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
      for (const conjunct of this.splitAnd(ens)) {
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

  private collectModuleScopeNames(): Set<string> {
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
    for (const mp of this.params.values()) {
      names.add(mp.name);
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
    for (const sym of this.emittedSymbols) {
      names.add(sym.name);
    }
    return names;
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

    if (frozen) {
      if (frozen.recordName !== recordDecl.name) {
        throw new Error(
          `Frozen candidate universe for '${fn.name}' expected record '${frozen.recordName}', found '${recordDecl.name}'`,
        );
      }
      universeCode = frozen.code;
      localDeps = [...frozen.localDeps];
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
          const inputVals = sameTypeBinders.map(pb => qField(qVar(pb), f.name));
          let trialSet: QExpr;
          if (f.type!.kind === "bool") {
            trialSet = qCallGlobal("Set", [qBool(false), qBool(true)]);
          } else if (f.type!.kind === "int" || f.type!.kind === "nat") {
            trialSet = qCallGlobal("Set", [
              ...inputVals,
              qInt("0"),
              qBinop("-", qField(qVar(baseB), f.name), qInt("1"), false),
              qBinop("+", qField(qVar(baseB), f.name), qInt("1"), false),
            ]);
            if (f.type!.kind === "nat") {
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
          const { ensCode, hasResultDomain } = this.withDefScope(
            ensKey,
            decl.params,
            [{ sourceName: "\\result", binder: this.binders.create(resHint, { ty: retTy, avoid: this.typeNames }) }],
            ({ allBinders }) => {
              const resDom = this.extractResultDomain(decl);
              const guardCandidates = resDom !== null || wantsCandidates;
              const clauses = decl.ensures.map(e => this.emitEnsuresClause(e, guardCandidates, decl.name, ensKey));
              const { code } = renderPureDef({
                name: ensKey,
                params: allBinders,
                retTy: "bool",
                clauses,
                clauseJoiner: " and\n    ",
              });
              return { ensCode: code, hasResultDomain: resDom !== null };
            },
          );
          out.push(ensCode);
          out.push("");
          ensuresEmitted = true;
          this.emittedEnsures.push(decl.name);
          this.emittedSymbols.push({ name: ensKey, kind: "ensures predicate" });
          this.recordLocalCalls(decl.name, "ensures", decl.ensures);

          if (hasResultDomain) {
            const probe = this.options.explainProbe;
            const validKey = `${decl.name}_valid`;
            if (
              probe &&
              probe.fnName === decl.name &&
              !decl.isExtern &&
              decl.returnTy.kind === "bool" &&
              probe.originalFn.returnTy.kind === "bool" &&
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
                    clauses: probe.originalFn.ensures.map(e =>
                      this.emitEnsuresClause(e, true, decl.name, origEnsKey),
                    ),
                    clauseJoiner: " and\n    ",
                  }).code,
              );
              this.recordLocalCalls(decl.name, "ensures", probe.originalFn.ensures, origEnsKey);

              const origValidCode = this.withDefScope(
                origEnsKey,
                decl.params,
                [],
                ({ allBinders, paramBinders, modelBinders }) => {
                  const resDomQ = this.extractResultDomain(decl)!;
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
                    clauses: [qMethod(resDomQ, "filter", [qLambda([rB], qCallGlobal(origEnsName, callArgs))])],
                  }).code;
                },
              );

              const mutValidCode = this.withDefScope(
                ensKey,
                decl.params,
                [],
                ({ allBinders, paramBinders, modelBinders }) => {
                  const resDomQ = this.extractResultDomain(decl)!;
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
                    clauses: [qMethod(resDomQ, "filter", [qLambda([rB], qCallGlobal(ensKey, callArgs))])],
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
                  const resDomQ = this.extractResultDomain(decl)!;
                  const rB = this.binders.create("_r");
                  const callArgs = [
                    ...this.modelArgExprs(ensKey, modelBinders),
                    ...paramBinders.map(qVar),
                    qVar(rB),
                  ];
                  const ensCall = qCallGlobal(ensKey, callArgs);
                  const filterBody = decl.returnTy.kind === "nat"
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
    const lines: string[] = [
      `// Generated by lemmascript-quint from ${sourceName}`,
      `// Regenerate with: lemmascript-quint emit ${sourceName}`,
      `module ${modName} {`,
      "",
      ...this.emitTypeDecls(),
      ...this.emitFunctions(),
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
