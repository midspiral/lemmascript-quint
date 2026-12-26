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
 *   - Bounded nondeterministic contract oracles (`<fn>_valid`) + contract-backed
 *     selectors for bounded scalar contracts
 *
 * See TRANSLATION.md for the plain-English specification of every lowering rule.
 */

import path from "node:path";
import type {
  TExpr,
  TParam,
  TStmt,
  Ty,
  TypeDeclInfo,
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
  /** Exact emitted `pure def <fn>_universe(...): Set[<Record>] = ...` block. */
  code: string;
  /** Direct local helper function names referenced by the frozen universe definition. */
  localDeps: string[];
  /** Return record type name, for validation/diagnostics. */
  recordName: string;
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
};

interface UnionMeta {
  decl: TypeDeclInfo;
  discriminant: string;
  ctorName: Map<string, string>;
  variantByName: Map<string, VariantInfo>;
  fieldOwners: Map<string, { variant: VariantInfo; ctor: string; ty: Ty }[]>;
}

const QUINT_RESERVED = new Set([
  "all", "any", "and", "or", "not", "iff", "implies", "if", "else", "match",
  "val", "var", "def", "pure", "action", "temporal", "run", "type", "const",
  "module", "import", "export", "from", "as", "nondet", "oneOf", "in",
  "item", "result", "List", "Set", "Map", "int", "bool", "str",
]);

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

function safeParamName(name: string): string {
  if (name === "item") return "_item";
  return QUINT_RESERVED.has(name) ? `_${name}` : name;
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
  private renameStack: Map<string, string>[] = [];
  private emittedLocalRefs: { fn: string; section: "requires" | "ensures" | "helper" | "candidates"; callee: string }[] = [];

  constructor(private mod: QuintInputModule, private options: InternalQuintEmitOptions = {}) {
    for (const fn of mod.functions) {
      this.localFnNames.add(fn.name);
    }
    for (const td of mod.typeDecls) {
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

  private lookupVar(name: string): string {
    for (let i = this.renameStack.length - 1; i >= 0; i--) {
      const hit = this.renameStack[i].get(name);
      if (hit !== undefined) return hit;
    }
    return safeParamName(name);
  }

  private withRenames<T>(map: Map<string, string> | Record<string, string>, fn: () => T): T {
    this.renameStack.push(map instanceof Map ? new Map(map) : new Map(Object.entries(map)));
    try {
      return fn();
    } finally {
      this.renameStack.pop();
    }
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

  private tryEmitDiscriminantTest(e: Extract<TExpr, { kind: "binop" }>): string | null {
    if (e.op !== "===" && e.op !== "==" && e.op !== "!==" && e.op !== "!=") return null;
    const check = (lhs: TExpr, rhs: TExpr): string | null => {
      if (lhs.kind === "field" && rhs.kind === "str") {
        const obj = lhs.obj as TExpr;
        if (obj.ty?.kind === "user") {
          const meta = this.unions.get(obj.ty.name);
          if (meta && lhs.field === meta.discriminant && meta.variantByName.has(rhs.value as string)) {
            const call = `${meta.decl.name}_is_${sanitizeIdent(rhs.value as string)}(${this.emitExpr(obj)})`;
            return e.op === "===" || e.op === "==" ? call : `not(${call})`;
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
    switch (e.kind) {
      case "call": {
        const fnE = e.fn as TExpr;
        if (fnE.kind === "var" && this.localFnNames.has(fnE.name as string)) {
          out.add(fnE.name as string);
        } else {
          this.collectLocalCalls(fnE, out);
        }
        for (const a of e.args as TExpr[]) this.collectLocalCalls(a, out);
        break;
      }
      case "binop":
        this.collectLocalCalls(e.left as TExpr, out);
        this.collectLocalCalls(e.right as TExpr, out);
        break;
      case "unop":
      case "checkedUnwrap":
        this.collectLocalCalls(e.expr as TExpr, out);
        break;
      case "index":
        this.collectLocalCalls(e.obj as TExpr, out);
        this.collectLocalCalls(e.idx as TExpr, out);
        break;
      case "field":
        this.collectLocalCalls(e.obj as TExpr, out);
        break;
      case "conditional":
        this.collectLocalCalls(e.cond as TExpr, out);
        this.collectLocalCalls(e.then as TExpr, out);
        this.collectLocalCalls(e.else as TExpr, out);
        break;
      case "arrayLiteral":
        for (const x of e.elems as TExpr[]) this.collectLocalCalls(x, out);
        break;
      case "record":
        if (e.spread) this.collectLocalCalls(e.spread as TExpr, out);
        for (const f of e.fields as { name: string; value: TExpr }[]) this.collectLocalCalls(f.value, out);
        break;
      case "forall":
      case "exists":
        this.collectLocalCalls(e.body as TExpr, out);
        break;
      default:
        break;
    }
  }

  private collectStmtLocalCalls(stmts: TStmt[], out: Set<string>): void {
    for (const st of stmts) {
      if (st.kind === "let") {
        this.collectLocalCalls(st.init as TExpr, out);
      } else if (st.kind === "return") {
        this.collectLocalCalls(st.value as TExpr, out);
      } else if (st.kind === "if") {
        this.collectLocalCalls(st.cond as TExpr, out);
        this.collectStmtLocalCalls(st.then as TStmt[], out);
        this.collectStmtLocalCalls(st.else as TStmt[], out);
      }
    }
  }

  private recordLocalCalls(
    fn: string,
    section: "requires" | "ensures" | "helper" | "candidates",
    exprs: TExpr[],
  ): Set<string> {
    const calls = new Set<string>();
    for (const e of exprs) this.collectLocalCalls(e, calls);
    for (const callee of calls) {
      this.emittedLocalRefs.push({ fn, section, callee });
    }
    return calls;
  }

  private recordHelperMeta(fnName: string, definition: string, callees: Iterable<string>): void {
    this.helperDefinitions.set(fnName, definition);
    const set = this.helperCalls.get(fnName) ?? new Set<string>();
    for (const c of callees) {
      if (c !== fnName) set.add(c);
    }
    this.helperCalls.set(fnName, set);
  }

  private extractIntDomain(v: string, guard: TExpr): { domain: string; extra: TExpr[] } | null {
    if (guard.kind === "binop" && guard.op === "||") {
      const d1 = this.extractIntDomain(v, guard.left as TExpr);
      const d2 = this.extractIntDomain(v, guard.right as TExpr);
      if (d1 && d2) {
        const extra = (d1.extra.length === 0 && d2.extra.length === 0) ? [] : [guard];
        return { domain: `${d1.domain}.union(${d2.domain})`, extra };
      }
      return null;
    }

    const conjuncts = this.splitAnd(guard);
    let lo: string | null = null;
    let loExpr: TExpr | null = null;
    let hi: string | null = null;
    let hiExpr: TExpr | null = null;
    let hiLenObj: string | null = null;
    let eqVal: string | null = null;
    const extra: TExpr[] = [];

    const arrayLengthOwner = (expr: TExpr): string | null => {
      if (expr.kind === "field" && expr.field === "length" && (expr.obj as TExpr).ty?.kind === "array") {
        return this.emitExpr(expr.obj as TExpr);
      }
      return null;
    };

    for (const c of conjuncts) {
      if (c.kind === "binop") {
        const left = c.left as TExpr;
        const right = c.right as TExpr;
        const op = c.op as string;
        if ((op === "===" || op === "==") && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (eqVal === null) eqVal = this.emitExpr(right); else extra.push(c);
          continue;
        }
        if ((op === "===" || op === "==") && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (eqVal === null) eqVal = this.emitExpr(left); else extra.push(c);
          continue;
        }
        if (op === "<=" && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (lo === null) { lo = this.emitExpr(left); loExpr = c; } else extra.push(c);
          continue;
        }
        if (op === "<" && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (lo === null) { lo = `(${this.emitExpr(left)} + 1)`; loExpr = c; } else extra.push(c);
          continue;
        }
        if (op === ">=" && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (lo === null) { lo = this.emitExpr(right); loExpr = c; } else extra.push(c);
          continue;
        }
        if (op === ">" && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (lo === null) { lo = `(${this.emitExpr(right)} + 1)`; loExpr = c; } else extra.push(c);
          continue;
        }
        if (op === "<" && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (hi === null) {
            hi = `(${this.emitExpr(right)} - 1)`;
            hiExpr = c;
            hiLenObj = arrayLengthOwner(right);
          } else extra.push(c);
          continue;
        }
        if (op === "<=" && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (hi === null) { hi = this.emitExpr(right); hiExpr = c; } else extra.push(c);
          continue;
        }
        if (op === ">" && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (hi === null) {
            hi = `(${this.emitExpr(left)} - 1)`;
            hiExpr = c;
            hiLenObj = arrayLengthOwner(left);
          } else extra.push(c);
          continue;
        }
        if (op === ">=" && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (hi === null) { hi = this.emitExpr(left); hiExpr = c; } else extra.push(c);
          continue;
        }
        if ((op === "<=" || op === "<") && left.kind === "binop" && left.op === "+" && !this.mentionsVar(right, v)) {
          const ll = left.left as TExpr;
          const lr = left.right as TExpr;
          let offset: TExpr | null = null;
          if (this.isVarNamed(ll, v) && !this.mentionsVar(lr, v)) offset = lr;
          else if (this.isVarNamed(lr, v) && !this.mentionsVar(ll, v)) offset = ll;
          if (offset) {
            if (hi === null) {
              const base = `(${this.emitExpr(right)} - ${this.emitExpr(offset)})`;
              hi = op === "<=" ? base : `(${base} - 1)`;
              hiExpr = c;
            } else {
              extra.push(c);
            }
            continue;
          }
        }
      }
      extra.push(c);
    }

    if (eqVal !== null) {
      const preserved: TExpr[] = [];
      if (loExpr) preserved.push(loExpr);
      if (hiExpr) preserved.push(hiExpr);
      preserved.push(...extra);
      return { domain: `Set(${eqVal})`, extra: preserved };
    }
    if (lo !== null && hi !== null) {
      if (lo === "0" && hiLenObj !== null) {
        return { domain: `${hiLenObj}.indices()`, extra };
      }
      return { domain: `${lo}.to(${hi})`, extra };
    }
    return null;
  }

  private extractCollectionDomain(v: string, guard: TExpr): { domain: string; extra: TExpr[] } | null {
    const conjuncts = this.splitAnd(guard);
    let domain: string | null = null;
    const extra: TExpr[] = [];

    for (const c of conjuncts) {
      if (domain === null && c.kind === "binop" && c.op === "in") {
        const left = c.left as TExpr;
        const right = c.right as TExpr;
        if (this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          const rStr = this.emitExpr(right);
          if (right.ty?.kind === "set") {
            domain = rStr;
            continue;
          }
          if (right.ty?.kind === "map") {
            domain = `${rStr}.keys()`;
            continue;
          }
          if (right.ty?.kind === "array") {
            domain = `${rStr}.foldl(Set(), (_s, _el) => _s.union(Set(_el)))`;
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
          !this.mentionsVar(fnE.obj as TExpr, v)
        ) {
          const objStr = this.emitExpr(fnE.obj as TExpr);
          if (bid === "set.has") {
            domain = objStr;
            continue;
          }
          if (bid === "map.has") {
            domain = `${objStr}.keys()`;
            continue;
          }
          if (bid === "array.includes") {
            domain = `${objStr}.foldl(Set(), (_s, _el) => _s.union(Set(_el)))`;
            continue;
          }
        }
      }
      extra.push(c);
    }

    if (domain !== null) {
      return { domain, extra };
    }
    return null;
  }

  private emitQuantifier(kind: "forall" | "exists", v: string, body: TExpr): string {
    const qv = safeParamName(v);
    if (kind === "forall" && body.kind === "binop" && body.op === "==>") {
      const dom = this.extractIntDomain(v, body.left as TExpr) ?? this.extractCollectionDomain(v, body.left as TExpr);
      if (dom) {
        const rhs = this.withRenames({ [v]: qv }, () => {
          const concl = this.emitExpr(body.right as TExpr);
          if (dom.extra.length === 0) return concl;
          const extraCond = dom.extra.map(x => `(${this.emitExpr(x)})`).join(" and ");
          return `((${extraCond}) implies (${concl}))`;
        });
        return `${dom.domain}.forall(${qv} => ${rhs})`;
      }
    }
    if (kind === "exists") {
      const dom = this.extractIntDomain(v, body) ?? this.extractCollectionDomain(v, body);
      if (dom) {
        const pred = this.withRenames({ [v]: qv }, () => {
          if (dom.extra.length === 0) return "true";
          return dom.extra.map(x => `(${this.emitExpr(x)})`).join(" and ");
        });
        return `${dom.domain}.exists(${qv} => ${pred})`;
      }
    }
    throw new Error(`Cannot lower unbounded quantifier '${kind}(${v}, ...)' to finite Quint domain`);
  }

  private emitExpr(e: TExpr): string {
    if (e.ty?.kind === "real") {
      throw new Error("Real-valued expression is not supported in Quint contracts (Quint only supports exact integers)");
    }
    switch (e.kind) {
      case "var":
        return this.lookupVar(e.name as string);
      case "num":
        if (!Number.isInteger(e.value)) {
          throw new Error(`Non-integer numeric literal '${e.value}' is not supported in Quint contracts`);
        }
        return String(e.value);
      case "bigint":
        return String(e.value);
      case "bool":
        return e.value ? "true" : "false";
      case "str":
        return JSON.stringify(e.value);
      case "unop": {
        const inner = this.emitExpr(e.expr as TExpr);
        if (e.op === "!") return `not(${inner})`;
        if (e.op === "-") return `(-${inner})`;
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
          if (right.ty?.kind === "set") return `${l}.in(${r})`;
          if (right.ty?.kind === "map") return `${l}.in(${r}.keys())`;
          if (right.ty?.kind === "array") return `${r}.indices().exists(_idx => (${r}[_idx] == ${l}))`;
          throw new Error(`Unsupported 'in' target type '${right.ty?.kind}' in Quint contract emitter`);
        }
        const op = Object.hasOwn(QUINT_BINOPS, e.op as string) ? QUINT_BINOPS[e.op as string] : undefined;
        if (!op) {
          throw new Error(`Unsupported binary operator '${e.op}' in Quint contract emitter`);
        }
        return `(${this.emitExpr(e.left as TExpr)} ${op} ${this.emitExpr(e.right as TExpr)})`;
      }
      case "conditional":
        return `(if (${this.emitExpr(e.cond as TExpr)}) ${this.emitExpr(e.then as TExpr)} else ${this.emitExpr(e.else as TExpr)})`;
      case "index":
        return `${this.emitExpr(e.obj as TExpr)}[${this.emitExpr(e.idx as TExpr)}]`;
      case "field": {
        const obj = e.obj as TExpr;
        const field = e.field as string;
        const objStr = this.emitExpr(obj);
        if (field === "length" && obj.ty?.kind === "array") return `${objStr}.length()`;
        if (field === "size" && obj.ty?.kind === "set") return `${objStr}.size()`;
        if (field === "size" && obj.ty?.kind === "map") return `${objStr}.keys().size()`;
        if (obj.ty?.kind === "user") {
          const meta = this.unions.get(obj.ty.name);
          if (meta && meta.fieldOwners.has(field)) {
            return `${meta.decl.name}_${sanitizeIdent(field)}(${objStr})`;
          }
        }
        return `${objStr}.${field}`;
      }
      case "call": {
        const bid = (e as { builtinId?: string }).builtinId;
        const fnE = e.fn as TExpr;
        const rawArgs = e.args as TExpr[];
        if (fnE.kind === "field") {
          const obj = fnE.obj as TExpr;
          const objStr = this.emitExpr(obj);
          const method = fnE.field as string;
          if ((bid === "set.has" || (obj.ty?.kind === "set" && method === "has")) && rawArgs.length === 1) {
            return `(${this.emitExpr(rawArgs[0])}).in(${objStr})`;
          }
          if ((bid === "map.has" || (obj.ty?.kind === "map" && method === "has")) && rawArgs.length === 1) {
            return `(${this.emitExpr(rawArgs[0])}).in(${objStr}.keys())`;
          }
          if ((bid === "map.get" || (obj.ty?.kind === "map" && method === "get")) && rawArgs.length === 1) {
            return `${objStr}.get(${this.emitExpr(rawArgs[0])})`;
          }
          if ((bid === "map.keys" || (obj.ty?.kind === "map" && method === "keys")) && rawArgs.length === 0) {
            return `${objStr}.keys()`;
          }
          if ((bid === "array.includes" || (obj.ty?.kind === "array" && method === "includes")) && rawArgs.length === 1) {
            const needle = this.emitExpr(rawArgs[0]);
            return `${objStr}.indices().exists(_idx => (${objStr}[_idx] == ${needle}))`;
          }
        }
        const args = rawArgs.map(a => this.emitExpr(a)).join(", ");
        if (fnE.kind === "var") return `${fnE.name}(${args})`;
        return `${this.emitExpr(fnE)}(${args})`;
      }
      case "checkedUnwrap":
        return this.emitExpr(e.expr as TExpr);
      case "arrayLiteral":
        return `[${(e.elems as TExpr[]).map(x => this.emitExpr(x)).join(", ")}]`;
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
                if (rest.length === 0) return ctor;
                const payload = rest.map(f => `${f.name}: ${this.emitExpr(f.value)}`).join(", ");
                return `${ctor}({ ${payload} })`;
              }
            }
          }
        }
        if (e.spread) {
          const baseStr = this.emitExpr(e.spread as TExpr);
          if (fields.length === 0) return baseStr;
          const fieldStr = fields.map(f => `${f.name}: ${this.emitExpr(f.value)}`).join(", ");
          return `{ ...${baseStr}, ${fieldStr} }`;
        }
        const fieldStr = fields.map(f => `${f.name}: ${this.emitExpr(f.value)}`).join(", ");
        return `{ ${fieldStr} }`;
      }
      case "forall":
        return this.emitQuantifier("forall", e.var as string, e.body as TExpr);
      case "exists":
        return this.emitQuantifier("exists", e.var as string, e.body as TExpr);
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
        return { kind: "var", name: "_el", ty: node.ty ?? { kind: "unknown" } };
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

  private tryEmitFirstMatchFold(fn: TypedFnInfo): string | null {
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

    const elemName = headAlias ?? "_h";
    const cond = headAlias
      ? (!this.mentionsVar(matchCondRaw, xsName) && !this.mentionsVar(matchCondRaw, fn.name) ? matchCondRaw : null)
      : this.rewriteHeadStrict(matchCondRaw, xsName, fn.name);
    const val = headAlias
      ? (!this.mentionsVar(matchValRaw, xsName) && !this.mentionsVar(matchValRaw, fn.name) ? matchValRaw : null)
      : this.rewriteHeadStrict(matchValRaw, xsName, fn.name);
    if (!cond || !val) return null;

    const paramRenames: Record<string, string> = {};
    for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);
    paramRenames[elemName] = safeParamName(elemName);

    try {
      return this.withRenames(paramRenames, () => {
        const baseStr = this.emitExpr(baseExpr);
        const condStr = this.emitExpr(cond);
        const valStr = this.emitExpr(val);
        const elemParam = safeParamName(elemName);
        return `${safeParamName(xsName)}.foldl({ _found: false, _val: ${baseStr} }, (_acc, ${elemParam}) => if (_acc._found) _acc else if (${condStr}) { _found: true, _val: ${valStr} } else _acc)._val`;
      });
    } catch {
      return null;
    }
  }

  private tryEmitStructuralFold(fn: TypedFnInfo): string | null {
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

    const paramRenames: Record<string, string> = {};
    for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);

    try {
      return this.withRenames(paramRenames, () => {
        const baseStr = this.emitExpr(baseExpr);
        const letLines = lets.map(l => `      val ${safeParamName(l.name)} = ${this.emitExpr(l.init)}`);
        const termStr = this.emitExpr(rewrittenTerm);
        const xsParam = safeParamName(xsName);
        if (letLines.length === 0) {
          return `${xsParam}.foldl(${baseStr}, (_acc, _el) => _acc + (${termStr}))`;
        }
        return `${xsParam}.foldl(${baseStr}, (_acc, _el) => {\n${letLines.join("\n")}\n      _acc + (${termStr})\n    })`;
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

  private tryEmitRepeatList(fn: TypedFnInfo): string | null {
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
    const paramRenames: Record<string, string> = {};
    for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);
    const nParam = safeParamName(nName);
    try {
      return this.withRenames(paramRenames, () =>
        `range(0, ${nParam}).foldl([], (_acc, _i) => _acc.append(${this.emitExpr(elem)}))`,
      );
    } catch {
      return null;
    }
  }

  private tryEmitStructuralListMap(fn: TypedFnInfo): string | null {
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

    const paramRenames: Record<string, string> = {};
    for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);
    paramRenames[headAlias] = safeParamName(headAlias);

    try {
      return this.withRenames(paramRenames, () => {
        let exprStr = this.emitExpr(defaultElem);
        for (let b = branches.length - 1; b >= 0; b--) {
          exprStr = `(if (${this.emitExpr(branches[b].cond)}) ${this.emitExpr(branches[b].elem)} else ${exprStr})`;
        }
        return `${safeParamName(xsName)}.foldl([], (_acc, ${safeParamName(headAlias!)}) => _acc.append(${exprStr}))`;
      });
    } catch {
      return null;
    }
  }

  private tryEmitSliceUpdate(fn: TypedFnInfo): string | null {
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

    const paramRenames: Record<string, string> = {};
    for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);
    try {
      return this.withRenames(paramRenames, () => {
        const xsP = safeParamName(xsName);
        const stP = safeParamName(startName);
        const kP = safeParamName(kName);
        return `range(0, ${xsP}.length()).foldl([], (_acc, _i) => if (${stP} <= _i and _i < ${stP} + ${kP}) _acc.append(${this.emitExpr(newElem)}) else _acc.append(${xsP}[_i]))`;
      });
    } catch {
      return null;
    }
  }

  private extractResultDomain(fn: TypedFnInfo): string | null {
    if (fn.returnTy.kind === "bool") return "Set(true, false)";
    if (fn.returnTy.kind !== "int" && fn.returnTy.kind !== "nat") return null;
    let fallback: string | null = null;
    for (const ens of fn.ensures) {
      const dom = this.extractIntDomain("\\result", ens);
      if (dom) {
        if (dom.extra.length === 0) return dom.domain;
        if (fallback === null) fallback = dom.domain;
      }
    }
    if (fallback !== null) return fallback;
    if (fn.ensures.length > 1) {
      const combined = fn.ensures.reduce((acc, e): TExpr => ({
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

  private emitParams(params: TParam[]): string {
    return params.map(p => `${safeParamName(p.name)}: ${this.emitTy(p.ty)}`).join(", ");
  }

  private selectFunctions(): TypedFnInfo[] {
    if (!this.options.include || this.options.include.length === 0) {
      return this.mod.functions;
    }
    const byName = new Map(this.mod.functions.map(f => [f.name, f]));
    const wanted = new Set<string>();
    const queue: string[] = [];
    for (const name of this.options.include) {
      if (!byName.has(name)) {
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
    while (queue.length > 0) {
      const cur = byName.get(queue.shift()!)!;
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
      for (const ref of refs) {
        if (!wanted.has(ref) && byName.has(ref)) {
          wanted.add(ref);
          queue.push(ref);
        }
      }
    }
    return this.mod.functions.filter(f => wanted.has(f.name));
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
    paramSig: string,
    paramCall: string,
    retTy: string,
    paramRenames: Map<string, string>,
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

    const baseUsedNames = this.collectModuleScopeNames();
    for (const p of fn.params) {
      baseUsedNames.add(p.name);
      baseUsedNames.add(safeParamName(p.name));
    }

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
        this.emittedLocalRefs.push({ fn: fn.name, section: "candidates", callee });
      }
    } else {
      const fieldExprs = this.extractCandidateFieldExprs(fn, recordDecl);
      const fields = recordDecl.fields!;
      const usedNames = new Set(baseUsedNames);
      const exactVar = this.freshLocalName("_exact", usedNames);
      const startsVar = this.freshLocalName("_starts", usedNames);
      const baseVar = this.freshLocalName("_b", usedNames);
      const valVar = this.freshLocalName("_v", usedNames);

      const exactFields = this.withRenames(paramRenames, () =>
        fields.map(f => `${f.name}: ${this.emitExpr(fieldExprs.get(f.name)!)}`),
      );
      const sameTypeParams = fn.params
        .filter(p => p.ty.kind === "user" && p.ty.name === recordDecl.name)
        .map(p => safeParamName(p.name));

      const startElems = [exactVar, ...sameTypeParams].join(", ");
      const fieldVariationLines = fields.map((f, idx) => {
        const inputVals = sameTypeParams.map(p => `${p}.${f.name}`);
        let trialSet: string;
        if (f.type!.kind === "bool") {
          trialSet = "Set(false, true)";
        } else if (f.type!.kind === "int" || f.type!.kind === "nat") {
          trialSet = `Set(${[...inputVals, "0", `${baseVar}.${f.name} - 1`, `${baseVar}.${f.name} + 1`].join(", ")})`;
        } else {
          trialSet = `Set(${[...inputVals, '""', '"__other__"'].join(", ")})`;
        }
        const mapped = `${trialSet}.map(${valVar} => { ...${baseVar}, ${f.name}: ${valVar} })`;
        return idx === 0 ? `        ${mapped}` : `          .union(${mapped})`;
      });

      const universeDecl = paramSig
        ? `  pure def ${fn.name}_universe(${paramSig}): Set[${retTy}] = {`
        : `  pure val ${fn.name}_universe: Set[${retTy}] = {`;
      const uLines: string[] = [
        universeDecl,
        `    val ${exactVar} = {`,
        ...exactFields.map((line, i) => `      ${line}${i < exactFields.length - 1 ? "," : ""}`),
        `    }`,
        `    val ${startsVar} = Set(${startElems})`,
        `    ${startsVar}.union(`,
        `      ${startsVar}.map(${baseVar} =>`,
        ...fieldVariationLines,
        `      ).flatten()`,
        `    )`,
        `  }`,
      ];
      universeCode = uLines.join("\n");

      const depSet = this.recordLocalCalls(fn.name, "candidates", [...fieldExprs.values()]);
      localDeps = [...depSet];
    }

    const candUsedNames = new Set(baseUsedNames);
    const rVar = this.freshLocalName("_r", candUsedNames);
    const callWithR = paramCall ? `${paramCall}, ${rVar}` : rVar;
    const candidatesDecl = paramSig
      ? `  pure def ${fn.name}_candidates(${paramSig}): Set[${retTy}] =`
      : `  pure val ${fn.name}_candidates: Set[${retTy}] =`;
    const universeRef = paramCall ? `${fn.name}_universe(${paramCall})` : `${fn.name}_universe`;

    out.push(`  // Finite candidate universe derived from ${fn.name}'s LemmaScript contract`);
    out.push(universeCode);
    out.push("");
    out.push(`  // Finite contract-filtered candidates for ${fn.name}`);
    out.push(candidatesDecl);
    out.push(`    ${universeRef}.filter(${rVar} => ${fn.name}_ensures(${callWithR}))`);
    out.push("");

    this.candidateUniverses.set(fn.name, {
      code: universeCode,
      localDeps,
      recordName: recordDecl.name,
    });
    this.emittedCandidates.push(fn.name);
    this.emittedSymbols.push({ name: `${fn.name}_universe`, kind: "candidate helper" });
    this.emittedSymbols.push({ name: `${fn.name}_candidates`, kind: "candidate helper" });

    return out;
  }

  private emitFunctions(): string[] {
    const out: string[] = [];
    const targetFunctions = this.selectFunctions();
    const targetNames = new Set(targetFunctions.map(f => f.name));

    const requestedCandidates: string[] = [];
    const candidateSet = new Set<string>();
    for (const rawName of this.options.candidates ?? []) {
      const name = rawName.trim();
      if (!name || candidateSet.has(name)) continue;
      candidateSet.add(name);
      requestedCandidates.push(name);
      if (!this.localFnNames.has(name)) {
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

    for (const fn of targetFunctions) {
      const hasContracts = fn.requires.length > 0 || fn.ensures.length > 0;
      const wantsCandidates = candidateSet.has(fn.name);
      const paramRenames = new Map<string, string>();
      for (const p of fn.params) paramRenames.set(p.name, safeParamName(p.name));

      let paramSig: string;
      let retTy: string;
      try {
        paramSig = this.emitParams(fn.params);
        retTy = this.emitTy(fn.returnTy);
      } catch (err) {
        const msg = err instanceof Error ? err.message : String(err);
        if (hasContracts || wantsCandidates || this.options.include?.includes(fn.name)) {
          this.diagnostics.push({ severity: "error", fn: fn.name, section: "type", message: msg });
          out.push(`  // Note: ${fn.name} omitted (${msg})`);
          out.push("");
        }
        continue;
      }
      const paramCall = fn.params.map(p => safeParamName(p.name)).join(", ");

      if (fn.requires.length > 0) {
        try {
          const reqStr = this.withRenames(paramRenames, () =>
            fn.requires.map(r => `(${this.emitExpr(r)})`).join(" and "),
          );
          out.push(`  pure def ${fn.name}_requires(${paramSig}): bool =`);
          out.push(`    ${reqStr}`);
          out.push("");
          this.emittedRequires.push(fn.name);
          this.emittedSymbols.push({ name: `${fn.name}_requires`, kind: "requires predicate" });
          this.recordLocalCalls(fn.name, "requires", fn.requires);
        } catch (err) {
          const msg = err instanceof Error ? err.message : String(err);
          this.diagnostics.push({ severity: "error", fn: fn.name, section: "requires", message: msg });
          out.push(`  // Note: ${fn.name}_requires omitted (${msg})`);
          out.push("");
        }
      }

      const defSpec = this.tryExtractDefinitionalSpec(fn);
      if (defSpec) {
        try {
          const bodyStr = this.withRenames(paramRenames, () => this.emitExpr(defSpec));
          const defCode = `  pure def ${fn.name}(${paramSig}): ${retTy} =\n    ${bodyStr}`;
          out.push(defCode);
          out.push("");
          this.emittedPureFns.add(fn.name);
          this.emittedSymbols.push({ name: fn.name, kind: "pure helper" });
          const callees = this.recordLocalCalls(fn.name, "helper", [defSpec]);
          this.recordHelperMeta(fn.name, defCode, callees);
        } catch {
          // Diagnosed cleanly when emitting `<fn>_ensures` below
        }
      } else {
        const foldBody =
          this.tryEmitStructuralFold(fn) ??
          this.tryEmitFirstMatchFold(fn) ??
          this.tryEmitRepeatList(fn) ??
          this.tryEmitStructuralListMap(fn) ??
          this.tryEmitSliceUpdate(fn);
        if (foldBody) {
          const defCode = `  pure def ${fn.name}(${paramSig}): ${retTy} =\n    ${foldBody}`;
          out.push(defCode);
          out.push("");
          this.emittedPureFns.add(fn.name);
          this.emittedSymbols.push({ name: fn.name, kind: "pure helper" });
          const bodyCalls = new Set<string>();
          if (fn.body) this.collectStmtLocalCalls(fn.body, bodyCalls);
          this.recordHelperMeta(fn.name, defCode, bodyCalls);
        }
      }

      let ensuresEmitted = false;
      if (fn.ensures.length > 0) {
        const resName = fn.params.some(p => p.name === "res") ? "_res" : "res";
        try {
          const ensRenames = new Map(paramRenames);
          ensRenames.set("\\result", resName);
          const ensStr = this.withRenames(ensRenames, () =>
            fn.ensures.map(e => `(${this.emitExpr(e)})`).join(" and\n    "),
          );
          const ensParams = paramSig ? `${paramSig}, ${resName}: ${retTy}` : `${resName}: ${retTy}`;
          const ensCode = `  pure def ${fn.name}_ensures(${ensParams}): bool =\n    ${ensStr}`;
          out.push(ensCode);
          out.push("");
          ensuresEmitted = true;
          this.emittedEnsures.push(fn.name);
          this.emittedSymbols.push({ name: `${fn.name}_ensures`, kind: "ensures predicate" });
          const ensCalls = this.recordLocalCalls(fn.name, "ensures", fn.ensures);

          const resDomain = this.withRenames(paramRenames, () => this.extractResultDomain(fn));
          if (resDomain) {
            const probe = this.options.explainProbe;
            if (
              probe &&
              probe.fnName === fn.name &&
              fn.returnTy.kind === "bool" &&
              probe.originalFn.returnTy.kind === "bool" &&
              probe.originalFn.ensures.length > 0
            ) {
              const probeUsed = this.collectModuleScopeNames();
              for (const p of fn.params) {
                probeUsed.add(p.name);
                probeUsed.add(safeParamName(p.name));
              }
              const origEnsName = this.freshLocalName(`__lsq_orig_${fn.name}_ensures`, probeUsed);
              const origValidName = this.freshLocalName(`__lsq_orig_${fn.name}_valid`, probeUsed);
              const mutValidName = this.freshLocalName(`__lsq_mut_${fn.name}_valid`, probeUsed);
              const origVar = this.freshLocalName("_orig", probeUsed);
              const mutVar = this.freshLocalName("_mut", probeUsed);
              const rVar = this.freshLocalName("_r", probeUsed);

              const origEnsStr = this.withRenames(ensRenames, () =>
                probe.originalFn.ensures.map(e => `(${this.emitExpr(e)})`).join(" and\n    "),
              );
              this.recordLocalCalls(fn.name, "ensures", probe.originalFn.ensures);
              const callWithProbeR = paramCall ? `${paramCall}, ${rVar}` : rVar;
              const origValidDecl = paramSig
                ? `  pure def ${origValidName}(${paramSig}): Set[bool] =`
                : `  pure val ${origValidName}: Set[bool] =`;
              const mutValidDecl = paramSig
                ? `  pure def ${mutValidName}(${paramSig}): Set[bool] =`
                : `  pure val ${mutValidName}: Set[bool] =`;
              const validDecl = paramSig
                ? `  pure def ${fn.name}_valid(${paramSig}): Set[bool] = {`
                : `  pure val ${fn.name}_valid: Set[bool] = {`;
              const origValidCall = paramCall ? `${origValidName}(${paramCall})` : origValidName;
              const mutValidCall = paramCall ? `${mutValidName}(${paramCall})` : mutValidName;
              const argsExpr =
                fn.params.length === 0
                  ? '"()"'
                  : fn.params.length === 1
                    ? safeParamName(fn.params[0].name)
                    : `(${paramCall})`;

              out.push(`  pure def ${origEnsName}(${ensParams}): bool =`);
              out.push(`    ${origEnsStr}`);
              out.push("");
              out.push(origValidDecl);
              out.push(`    ${resDomain}.filter(${rVar} => ${origEnsName}(${callWithProbeR}))`);
              out.push("");
              out.push(mutValidDecl);
              out.push(`    ${resDomain}.filter(${rVar} => ${fn.name}_ensures(${callWithProbeR}))`);
              out.push("");
              out.push(`  // Explain probe: compares original vs mutated ${fn.name}_valid answers`);
              out.push(validDecl);
              out.push(`    val ${origVar} = ${origValidCall}`);
              out.push(`    val ${mutVar} = ${mutValidCall}`);
              out.push(`    if (${origVar} != ${mutVar})`);
              out.push(`      (`);
              out.push(`        q::debug("__LSQ_ORIG_${probe.tagToken}__", ${origVar}),`);
              out.push(`        q::debug("__LSQ_MUT_${probe.tagToken}__", ${mutVar}),`);
              out.push(`        q::debug("__LSQ_ARGS_${probe.tagToken}__", ${argsExpr}),`);
              out.push(`        q::debug("__LSQ_END_${probe.tagToken}__", true)`);
              out.push(`      )._2`);
              out.push(`    else ${mutVar}`);
              out.push(`  }`);
              out.push("");
              this.emittedOracles.push(fn.name);
              this.emittedSymbols.push({ name: `${fn.name}_valid`, kind: "oracle" });
            } else {
              const validParamNames = new Set(fn.params.map(p => safeParamName(p.name)));
              const rVar = validParamNames.has("_r") ? this.freshLocalName("_r", validParamNames) : "_r";
              const callWithR = paramCall ? `${paramCall}, ${rVar}` : rVar;
              const validCode = `  pure def ${fn.name}_valid(${paramSig}): Set[${retTy}] =\n    ${resDomain}.filter(${rVar} => ${fn.name}_ensures(${callWithR}))`;
              out.push(`  // Nondeterministic oracle: ALL return values permitted by ${fn.name}'s LemmaScript contract`);
              out.push(validCode);
              out.push("");
              this.emittedOracles.push(fn.name);
              this.emittedSymbols.push({ name: `${fn.name}_valid`, kind: "oracle" });

              if (!this.emittedPureFns.has(fn.name) && (fn.returnTy.kind === "int" || fn.returnTy.kind === "nat")) {
                const selCode = `  pure def ${fn.name}(${paramSig}): ${retTy} =\n    ${fn.name}_valid(${paramCall}).fold(-1, (_acc, _r) => _r)`;
                out.push(`  // Contract-backed selector (unique when ${fn.name}'s contract is uniquely determining)`);
                out.push(selCode);
                out.push("");
                this.emittedPureFns.add(fn.name);
                this.emittedSymbols.push({ name: fn.name, kind: "contract selector" });
                this.recordHelperMeta(fn.name, `${ensCode}\n${validCode}\n${selCode}`, ensCalls);
              }
            }
          }
        } catch (err) {
          const msg = err instanceof Error ? err.message : String(err);
          this.diagnostics.push({ severity: "error", fn: fn.name, section: "ensures", message: msg });
          out.push(`  // Note: ${fn.name}_ensures omitted (${msg})`);
          out.push("");
        }
      }

      if (wantsCandidates) {
        try {
          out.push(...this.emitCandidateHelpers(fn, paramSig, paramCall, retTy, paramRenames, ensuresEmitted));
        } catch (err) {
          const msg = err instanceof Error ? err.message : String(err);
          this.diagnostics.push({ severity: "error", fn: fn.name, section: "candidates", message: msg });
          out.push(`  // Note: ${fn.name}_candidates omitted (${msg})`);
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
    for (const ref of this.emittedLocalRefs) {
      if (!this.emittedPureFns.has(ref.callee)) {
        const key = `${ref.fn}:${ref.section}:${ref.callee}`;
        if (reportedMissing.has(key)) continue;
        reportedMissing.add(key);
        this.diagnostics.push({
          severity: "error",
          fn: ref.fn,
          section: ref.section,
          message: `Contract references local function '${ref.callee}', which has no non-recursive Quint lowering`,
        });
      }
    }

    return out;
  }

  emit(sourceName: string): QuintEmitResult & { meta: QuintEmitMetadata } {
    const base = path.basename(sourceName, ".ts");
    const modName = this.options.moduleName ?? `${sanitizeIdent(base)}_contracts`;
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
    const emitted: QuintEmitResult["emitted"] = {
      types: [...this.emittedTypes],
      helpers: [...this.emittedPureFns],
      requires: [...this.emittedRequires],
      ensures: [...this.emittedEnsures],
      oracles: [...this.emittedOracles],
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
