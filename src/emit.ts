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
import { checkUniqueness } from "./uniqueness.js";
import { relationalDomain } from "./relations.js";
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
  section: "type" | "requires" | "ensures" | "helper";
  message: string;
}

export interface QuintEmitOptions {
  moduleName?: string;
  /** When true (default), `emitQuintFile` throws `QuintEmitError` on any error diagnostic. */
  strict?: boolean;
  /** Optional allowlist of function names to export (plus their local dependencies). */
  include?: string[];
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
    definitions: string[];
    folds: string[];
    /** Scalar oracles whose uniqueness was checked by Dafny. */
    selectors: string[];
    /** Oracles with no deterministic scalar projection. */
    relational: string[];
    unproven: Record<string, string>;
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

function collectExprNames(e: TExpr, out: Set<string>): void {
  switch (e.kind) {
    case "var":
      out.add(String(e.name));
      out.add(safeParamName(String(e.name)));
      break;
    case "binop":
      collectExprNames(e.left as TExpr, out);
      collectExprNames(e.right as TExpr, out);
      break;
    case "unop":
    case "checkedUnwrap":
      collectExprNames(e.expr as TExpr, out);
      break;
    case "index":
      collectExprNames(e.obj as TExpr, out);
      collectExprNames(e.idx as TExpr, out);
      break;
    case "field":
      collectExprNames(e.obj as TExpr, out);
      break;
    case "call":
      collectExprNames(e.fn as TExpr, out);
      for (const a of e.args as TExpr[]) collectExprNames(a, out);
      break;
    case "conditional":
      collectExprNames(e.cond as TExpr, out);
      collectExprNames(e.then as TExpr, out);
      collectExprNames(e.else as TExpr, out);
      break;
    case "arrayLiteral":
      for (const x of e.elems as TExpr[]) collectExprNames(x, out);
      break;
    case "record":
      if (e.spread) collectExprNames(e.spread as TExpr, out);
      for (const f of e.fields as { name: string; value: TExpr }[]) collectExprNames(f.value, out);
      break;
    case "forall":
    case "exists":
      out.add(String(e.var));
      out.add(safeParamName(String(e.var)));
      collectExprNames(e.body as TExpr, out);
      break;
    default:
      break;
  }
}

function resultName(fn: TypedFnInfo): string {
  const used = new Set<string>([fn.name]);
  for (const p of fn.params) {
    used.add(p.name);
    used.add(safeParamName(p.name));
  }
  for (const r of fn.requires) collectExprNames(r, used);
  for (const e of fn.ensures) collectExprNames(e, used);
  let name = "res";
  while (used.has(name)) name = "_" + name;
  return name;
}

function andGuard(a: string | null, b: string | null): string | null {
  if (!a) return b;
  if (!b) return a;
  if (a === b) return a;
  return `(${a} and ${b})`;
}

function impliesGuard(cond: string, guard: string | null): string | null {
  return guard ? `(${cond} implies ${guard})` : null;
}

function combineAndExprs(exprs: TExpr[]): TExpr {
  return exprs.reduce((left, right): TExpr => ({
    kind: "binop",
    op: "&&",
    left,
    right,
    ty: { kind: "bool" },
  }));
}

interface ExtractedDomain {
  domain: string;
  extra: TExpr[];
  domainGuard: string | null;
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

class QuintEmitter {
  private unions = new Map<string, UnionMeta>();
  private records = new Map<string, TypeDeclInfo>();
  private localFnNames = new Set<string>();
  private localFns = new Map<string, TypedFnInfo>();
  private emittedPureFns = new Set<string>();
  private emittedTypes: string[] = [];
  private emittedRequires: string[] = [];
  private emittedEnsures: string[] = [];
  private emittedOracles: string[] = [];
  private foldCalls?: Set<string>;
  private selectors: string[] = [];
  private exact: string[] = [];
  private structural: string[] = [];
  private relational = new Set<string>();
  private unproven = new Map<string, string>();
  private diagnostics: QuintDiagnostic[] = [];
  private renameStack: Map<string, string>[] = [];
  private emittedLocalRefs: { fn: string; section: "requires" | "ensures" | "helper"; callee: string }[] = [];

  constructor(
    private mod: QuintInputModule,
    private options: QuintEmitOptions = {},
    private probe?: { target: string; order: "minimum" | "maximum" },
  ) {
    for (const fn of mod.functions) {
      this.localFnNames.add(fn.name);
      this.localFns.set(fn.name, fn);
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

  private withRenames<T>(map: Record<string, string>, fn: () => T): T {
    this.renameStack.push(new Map(Object.entries(map)));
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
        } else if (td.kind === "discriminated-union" && td.variants) {
          const meta = this.unions.get(td.name)!;
          const lines: string[] = [`  type ${td.name} =`];
          for (const v of td.variants) {
            const ctor = meta.ctorName.get(v.name)!;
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
            lines.push(
              `  pure def ${td.name}_is_${sanitizeIdent(v.name)}(x: ${td.name}): bool = match x { | ${pat} => true | _ => false }`,
            );
          }
          for (const [fname, owners] of meta.fieldOwners) {
            const fty = owners[0].ty;
            const arms = owners.map(o => `| ${o.ctor}(v) => v.${fname}`).join(" ");
            const needsWild = owners.length < td.variants.length;
            const wild = needsWild ? ` | _ => ${defaultExprForTy(fty, this.unions, this.records)}` : "";
            lines.push(
              `  pure def ${td.name}_${sanitizeIdent(fname)}(x: ${td.name}): ${this.emitTy(fty)} = match x { ${arms}${wild} }`,
            );
          }
          lines.push("");
          out.push(...lines);
          this.emittedTypes.push(td.name);
        } else if (td.kind === "string-union") {
          out.push(`  type ${td.name} = str`);
          out.push("");
          this.emittedTypes.push(td.name);
        } else if (td.kind === "alias" && td.aliasOfTy) {
          out.push(`  type ${td.name} = ${this.emitTy(td.aliasOfTy)}`);
          out.push("");
          this.emittedTypes.push(td.name);
        } else if (td.kind === "opaque") {
          out.push(`  type ${td.name} = int`);
          out.push("");
          this.emittedTypes.push(td.name);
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

  private recordLocalCalls(fn: string, section: "requires" | "ensures" | "helper", exprs: TExpr[]): void {
    const calls = new Set<string>();
    for (const e of exprs) this.collectLocalCalls(e, calls);
    for (const callee of calls) {
      this.emittedLocalRefs.push({ fn, section, callee });
    }
  }

  private boundGuard(boundExprs: TExpr[], prefix: TExpr[]): { wf: string | null; cond: string | null } {
    let raw: string | null = null;
    for (const expr of boundExprs) raw = andGuard(raw, this.exprGuard(expr));
    if (!raw) return { wf: null, cond: null };
    if (prefix.length === 0) return { wf: raw, cond: raw };
    const prefixExpr = combineAndExprs(prefix);
    const prefixWf = this.exprGuard(prefixExpr);
    const prefixStr = prefix.map(p => `(${this.emitExpr(p)})`).join(" and ");
    return {
      wf: andGuard(prefixWf, impliesGuard(`(${prefixStr})`, raw)),
      cond: andGuard(andGuard(prefixWf, `(${prefixStr})`), raw),
    };
  }

  private extractIntDomain(v: string, guard: TExpr): ExtractedDomain | null {
    if (guard.kind === "binop" && guard.op === "||") {
      const d1 = this.extractIntDomain(v, guard.left as TExpr);
      const d2 = this.extractIntDomain(v, guard.right as TExpr);
      if (d1 && d2) {
        const extra = (d1.extra.length === 0 && d2.extra.length === 0) ? [] : [guard];
        return {
          domain: `${d1.domain}.union(${d2.domain})`,
          extra,
          domainGuard: andGuard(d1.domainGuard, d2.domainGuard),
        };
      }
      return null;
    }

    const conjuncts = this.splitAnd(guard);
    let lo: string | null = null;
    let loBoundExprs: TExpr[] = [];
    let loPrefix: TExpr[] = [];
    let hi: string | null = null;
    let hiBoundExprs: TExpr[] = [];
    let hiPrefix: TExpr[] = [];
    let hiLenObj: { str: string; expr: TExpr } | null = null;
    let eqVal: string | null = null;
    let eqExpr: TExpr | null = null;
    let eqBoundExpr: TExpr | null = null;
    let eqPrefix: TExpr[] = [];
    const extra: TExpr[] = [];
    const nonVarPrefix: TExpr[] = [];

    const pushExtra = (c: TExpr) => {
      extra.push(c);
      if (!this.mentionsVar(c, v)) nonVarPrefix.push(c);
    };

    const arrayLengthOwner = (expr: TExpr): { str: string; expr: TExpr } | null => {
      if (expr.kind === "field" && expr.field === "length" && (expr.obj as TExpr).ty?.kind === "array") {
        return { str: this.emitExpr(expr.obj as TExpr), expr: expr.obj as TExpr };
      }
      return null;
    };

    for (const c of conjuncts) {
      if (c.kind === "binop") {
        const left = c.left as TExpr;
        const right = c.right as TExpr;
        const op = c.op as string;
        if ((op === "===" || op === "==") && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (eqVal === null && !(lo !== null && hi !== null && this.exprGuard(right) !== null)) {
            eqVal = this.emitExpr(right);
            eqExpr = c;
            eqBoundExpr = right;
            eqPrefix = [...nonVarPrefix];
          } else pushExtra(c);
          continue;
        }
        if ((op === "===" || op === "==") && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (eqVal === null && !(lo !== null && hi !== null && this.exprGuard(left) !== null)) {
            eqVal = this.emitExpr(left);
            eqExpr = c;
            eqBoundExpr = left;
            eqPrefix = [...nonVarPrefix];
          } else pushExtra(c);
          continue;
        }
        if (op === "<=" && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (lo === null) { lo = this.emitExpr(left); loBoundExprs = [left]; loPrefix = [...nonVarPrefix]; } else pushExtra(c);
          continue;
        }
        if (op === "<" && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (lo === null) { lo = `(${this.emitExpr(left)} + 1)`; loBoundExprs = [left]; loPrefix = [...nonVarPrefix]; } else pushExtra(c);
          continue;
        }
        if (op === ">=" && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (lo === null) { lo = this.emitExpr(right); loBoundExprs = [right]; loPrefix = [...nonVarPrefix]; } else pushExtra(c);
          continue;
        }
        if (op === ">" && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (lo === null) { lo = `(${this.emitExpr(right)} + 1)`; loBoundExprs = [right]; loPrefix = [...nonVarPrefix]; } else pushExtra(c);
          continue;
        }
        if (op === "<" && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (hi === null) {
            hi = `(${this.emitExpr(right)} - 1)`;
            hiBoundExprs = [right];
            hiPrefix = [...nonVarPrefix];
            hiLenObj = arrayLengthOwner(right);
          } else pushExtra(c);
          continue;
        }
        if (op === "<=" && this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          if (hi === null) { hi = this.emitExpr(right); hiBoundExprs = [right]; hiPrefix = [...nonVarPrefix]; } else pushExtra(c);
          continue;
        }
        if (op === ">" && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (hi === null) {
            hi = `(${this.emitExpr(left)} - 1)`;
            hiBoundExprs = [left];
            hiPrefix = [...nonVarPrefix];
            hiLenObj = arrayLengthOwner(left);
          } else pushExtra(c);
          continue;
        }
        if (op === ">=" && this.isVarNamed(right, v) && !this.mentionsVar(left, v)) {
          if (hi === null) { hi = this.emitExpr(left); hiBoundExprs = [left]; hiPrefix = [...nonVarPrefix]; } else pushExtra(c);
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
              hiBoundExprs = [right, offset];
              hiPrefix = [...nonVarPrefix];
            } else {
              pushExtra(c);
            }
            continue;
          }
        }
      }
      pushExtra(c);
    }

    if (eqVal !== null) {
      const preserved = conjuncts.filter(c => c !== eqExpr);
      const bg = this.boundGuard(eqBoundExpr ? [eqBoundExpr] : [], eqPrefix);
      const rawDomain = `Set(${eqVal})`;
      const domain = bg.cond ? `(if (${bg.cond}) ${rawDomain} else Set())` : rawDomain;
      return { domain, extra: preserved, domainGuard: bg.wf };
    }
    if (lo !== null && hi !== null) {
      if (lo === "0" && hiLenObj !== null) {
        const bg = this.boundGuard([hiLenObj.expr], hiPrefix);
        const rawDomain = `${hiLenObj.str}.indices()`;
        const domain = bg.cond ? `(if (${bg.cond}) ${rawDomain} else Set())` : rawDomain;
        return { domain, extra, domainGuard: bg.wf };
      }
      const loBg = this.boundGuard(loBoundExprs, loPrefix);
      const hiBg = this.boundGuard(hiBoundExprs, hiPrefix);
      const wf = andGuard(loBg.wf, hiBg.wf);
      const cond = andGuard(loBg.cond, hiBg.cond);
      const rawDomain = `${lo}.to(${hi})`;
      const domain = cond ? `(if (${cond}) ${rawDomain} else Set())` : rawDomain;
      return { domain, extra, domainGuard: wf };
    }
    return null;
  }

  private extractCollectionDomain(v: string, guard: TExpr): ExtractedDomain | null {
    const conjuncts = this.splitAnd(guard);
    let domain: string | null = null;
    let domainExpr: TExpr | null = null;
    let domainPrefix: TExpr[] = [];
    const extra: TExpr[] = [];
    const nonVarPrefix: TExpr[] = [];

    const pushExtra = (c: TExpr) => {
      extra.push(c);
      if (!this.mentionsVar(c, v)) nonVarPrefix.push(c);
    };

    for (const c of conjuncts) {
      if (domain === null && c.kind === "binop" && c.op === "in") {
        const left = c.left as TExpr;
        const right = c.right as TExpr;
        if (this.isVarNamed(left, v) && !this.mentionsVar(right, v)) {
          const rStr = this.emitExpr(right);
          if (right.ty?.kind === "set") {
            domain = rStr;
            domainExpr = right;
            domainPrefix = [...nonVarPrefix];
            continue;
          }
          if (right.ty?.kind === "map") {
            domain = `${rStr}.keys()`;
            domainExpr = right;
            domainPrefix = [...nonVarPrefix];
            continue;
          }
          if (right.ty?.kind === "array") {
            domain = `${rStr}.foldl(Set(), (_s, _el) => _s.union(Set(_el)))`;
            domainExpr = right;
            domainPrefix = [...nonVarPrefix];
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
            domainExpr = fnE.obj as TExpr;
            domainPrefix = [...nonVarPrefix];
            continue;
          }
          if (bid === "map.has") {
            domain = `${objStr}.keys()`;
            domainExpr = fnE.obj as TExpr;
            domainPrefix = [...nonVarPrefix];
            continue;
          }
          if (bid === "array.includes") {
            domain = `${objStr}.foldl(Set(), (_s, _el) => _s.union(Set(_el)))`;
            domainExpr = fnE.obj as TExpr;
            domainPrefix = [...nonVarPrefix];
            continue;
          }
        }
      }
      pushExtra(c);
    }

    if (domain !== null) {
      const bg = this.boundGuard(domainExpr ? [domainExpr] : [], domainPrefix);
      const guarded = bg.cond ? `(if (${bg.cond}) ${domain} else Set())` : domain;
      return { domain: guarded, extra, domainGuard: bg.wf };
    }
    return null;
  }

  private quantifierGuard(kind: "forall" | "exists", v: string, body: TExpr): string | null {
    const qv = safeParamName(v);
    if (kind === "forall" && body.kind === "binop" && body.op === "==>") {
      const dom = this.extractIntDomain(v, body.left as TExpr) ?? this.extractCollectionDomain(v, body.left as TExpr);
      if (dom) {
        const bodyGuard = this.withRenames({ [v]: qv }, () => {
          const conclGuard = this.exprGuard(body.right as TExpr);
          if (dom.extra.length === 0) return conclGuard;
          const extraGuard = this.exprGuard(combineAndExprs(dom.extra));
          if (!conclGuard) return extraGuard;
          const extraCond = dom.extra.map(x => `(${this.emitExpr(x)})`).join(" and ");
          return andGuard(extraGuard, impliesGuard(`(${extraCond})`, conclGuard));
        });
        const quantGuard = bodyGuard ? `${dom.domain}.forall(${qv} => ${bodyGuard})` : null;
        return andGuard(dom.domainGuard, quantGuard);
      }
    }
    if (kind === "exists") {
      const dom = this.extractIntDomain(v, body) ?? this.extractCollectionDomain(v, body);
      if (dom) {
        const bodyGuard = this.withRenames({ [v]: qv }, () =>
          dom.extra.length === 0 ? null : this.exprGuard(combineAndExprs(dom.extra)),
        );
        const quantGuard = bodyGuard ? `${dom.domain}.forall(${qv} => ${bodyGuard})` : null;
        return andGuard(dom.domainGuard, quantGuard);
      }
    }
    return null;
  }

  private exprGuard(e: TExpr): string | null {
    switch (e.kind) {
      case "var":
      case "num":
      case "bigint":
      case "str":
      case "bool":
      case "havoc":
        return null;
      case "unop":
      case "checkedUnwrap":
        return this.exprGuard(e.expr as TExpr);
      case "field":
        return this.exprGuard(e.obj as TExpr);
      case "index":
        return andGuard(this.exprGuard(e.obj as TExpr), this.exprGuard(e.idx as TExpr));
      case "arrayLiteral":
        return (e.elems as TExpr[]).reduce<string | null>((acc, x) => andGuard(acc, this.exprGuard(x)), null);
      case "record": {
        let g = e.spread ? this.exprGuard(e.spread as TExpr) : null;
        for (const f of e.fields as { name: string; value: TExpr }[]) {
          g = andGuard(g, this.exprGuard(f.value));
        }
        return g;
      }
      case "conditional": {
        const cond = e.cond as TExpr;
        const cg = this.exprGuard(cond);
        const tg = this.exprGuard(e.then as TExpr);
        const eg = this.exprGuard(e.else as TExpr);
        if (!tg && !eg) return cg;
        const condStr = this.emitExpr(cond);
        const branchGuard = tg && eg
          ? `(if (${condStr}) ${tg} else ${eg})`
          : tg
            ? `(${condStr} implies ${tg})`
            : `(not(${condStr}) implies ${eg})`;
        return andGuard(cg, branchGuard);
      }
      case "binop": {
        const left = e.left as TExpr;
        const right = e.right as TExpr;
        const lg = this.exprGuard(left);
        const rg = this.exprGuard(right);
        if (e.op === "&&" || e.op === "==>") {
          return andGuard(lg, rg ? impliesGuard(this.emitExpr(left), rg) : null);
        }
        if (e.op === "||") {
          return andGuard(lg, rg ? impliesGuard(`not(${this.emitExpr(left)})`, rg) : null);
        }
        return andGuard(lg, rg);
      }
      case "call": {
        const fnE = e.fn as TExpr;
        const rawArgs = e.args as TExpr[];
        let g: string | null = fnE.kind === "field"
          ? this.exprGuard(fnE.obj as TExpr)
          : fnE.kind === "var"
            ? null
            : this.exprGuard(fnE);
        for (const a of rawArgs) g = andGuard(g, this.exprGuard(a));
        if (fnE.kind === "var") {
          const callee = this.localFns.get(String(fnE.name));
          if (callee && callee.requires.length > 0) {
            const args = rawArgs.map(a => this.emitExpr(a)).join(", ");
            g = andGuard(g, `${callee.name}_requires(${args})`);
          }
        }
        return g;
      }
      case "forall":
      case "exists":
        return this.quantifierGuard(e.kind, e.var as string, e.body as TExpr);
      default:
        return null;
    }
  }

  private emitGuardedClause(e: TExpr): string {
    const exprStr = this.emitExpr(e);
    const guard = this.exprGuard(e);
    return guard ? `(${guard} and (${exprStr}))` : `(${exprStr})`;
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
        const op = QUINT_BINOPS[e.op as string];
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
        if (fnE.kind === "var") {
          if (this.localFnNames.has(String(fnE.name))) this.foldCalls?.add(String(fnE.name));
          return `${fnE.name}(${args})`;
        }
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
      for (const ref of refs) {
        if (!wanted.has(ref) && byName.has(ref)) {
          wanted.add(ref);
          queue.push(ref);
        }
      }
    }
    return this.mod.functions.filter(f => wanted.has(f.name));
  }

  private fold(fn: TypedFnInfo): string | null {
    return this.tryEmitStructuralFold(fn) ??
      this.tryEmitFirstMatchFold(fn) ??
      this.tryEmitRepeatList(fn) ??
      this.tryEmitStructuralListMap(fn) ??
      this.tryEmitSliceUpdate(fn);
  }

  private emitFunctions(): string[] {
    const out: string[] = [];
    const targetFunctions = this.selectFunctions();
    const functions = new Map(targetFunctions.map(f => [f.name, f]));
    const definitions = new Map<string, TExpr>();
    const folds = new Map<string, { body: string; calls: Set<string> }>();
    const candidates: TypedFnInfo[] = [];
    // Plan first so a forward reference can never borrow an unproved selector.
    for (const fn of targetFunctions) {
      const def = this.tryExtractDefinitionalSpec(fn);
      if (def) {
        definitions.set(fn.name, def);
        continue;
      }
      const calls = new Set<string>();
      this.foldCalls = calls;
      const body = this.fold(fn);
      this.foldCalls = undefined;
      if (body) folds.set(fn.name, { body, calls });
      else if (fn.ensures.length && ["int", "nat"].includes(fn.returnTy.kind)) {
        try {
          if (this.extractResultDomain(fn)) candidates.push(fn);
        } catch {
          // Normal emission reports unsupported expressions with their source section.
        }
      }
    }
    this.unproven = checkUniqueness(candidates);
    this.relational = new Set(this.unproven.keys());
    // A mutation sandbox can test explicit, concrete implementations of a
    // weakened relation. These are never available to public emission.
    if (this.probe) this.relational.delete(this.probe.target);
    // Propagate to definitions in any declaration order.
    let changed = true;
    while (changed) {
      changed = false;
      for (const [name, def] of definitions) {
        if (this.relational.has(name)) continue;
        const calls = new Set<string>();
        this.collectLocalCalls(def, calls);
        if ([...calls].some(c => this.relational.has(c))) {
          this.relational.add(name);
          changed = true;
        }
      }
    }

    for (const fn of targetFunctions) {
      const hasContracts = fn.requires.length > 0 || fn.ensures.length > 0;
      const paramRenames: Record<string, string> = {};
      for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);

      let paramSig: string;
      let retTy: string;
      try {
        paramSig = this.emitParams(fn.params);
        retTy = this.emitTy(fn.returnTy);
      } catch (err) {
        const msg = err instanceof Error ? err.message : String(err);
        if (hasContracts || this.options.include?.includes(fn.name)) {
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
            fn.requires.map(r => this.emitGuardedClause(r)).join(" and "),
          );
          out.push(`  pure def ${fn.name}_requires(${paramSig}): bool =`);
          out.push(`    ${reqStr}`);
          out.push("");
          this.emittedRequires.push(fn.name);
          this.recordLocalCalls(fn.name, "requires", fn.requires);
        } catch (err) {
          const msg = err instanceof Error ? err.message : String(err);
          this.diagnostics.push({ severity: "error", fn: fn.name, section: "requires", message: msg });
          out.push(`  // Note: ${fn.name}_requires omitted (${msg})`);
          out.push("");
        }
      }

      const defSpec = definitions.get(fn.name);
      if (defSpec && this.relational.has(fn.name)) {
        try {
          const calls = new Set<string>();
          this.collectLocalCalls(defSpec, calls);
          for (const callee of calls) {
            if (!this.relational.has(callee)) this.emittedLocalRefs.push({ fn: fn.name, section: "ensures", callee });
          }
          const domain = this.withRenames(paramRenames, () =>
            relationalDomain(fn, definitions, functions, this.relational, e => this.emitExpr(e)));
          const res = resultName(fn);
          out.push(`  pure def ${fn.name}_valid(${paramSig}): Set[${retTy}] =`, "    " + domain, "");
          out.push(`  pure def ${fn.name}_ensures(${paramSig ? paramSig + ", " : ""}${res}: ${retTy}): bool =`,
            `    ${res}.in(${fn.name}_valid(${paramCall}))`, "");
          this.emittedOracles.push(fn.name);
          this.emittedEnsures.push(fn.name);
        } catch (err) {
          this.diagnostics.push({ severity: "error", fn: fn.name, section: "ensures", message: (err as Error).message });
        }
        continue;
      }
      if (defSpec) {
        try {
          const bodyStr = this.withRenames(paramRenames, () => this.emitExpr(defSpec));
          out.push(`  pure def ${fn.name}(${paramSig}): ${retTy} =`);
          out.push(`    ${bodyStr}`);
          out.push("");
          this.emittedPureFns.add(fn.name);
          this.exact.push(fn.name);
          this.recordLocalCalls(fn.name, "helper", [defSpec]);
        } catch {
          // Diagnosed cleanly when emitting `<fn>_ensures` below
        }
      } else {
        const fold = folds.get(fn.name);
        if (fold) {
          for (const callee of fold.calls) this.emittedLocalRefs.push({ fn: fn.name, section: "helper", callee });
          out.push(`  pure def ${fn.name}(${paramSig}): ${retTy} =`);
          this.structural.push(fn.name);
          out.push(`    ${fold.body}`);
          out.push("");
          this.emittedPureFns.add(fn.name);
        }
      }

      if (fn.ensures.length > 0) {
        const resName = resultName(fn);
        try {
          const ensStr = this.withRenames({ ...paramRenames, "\\result": resName }, () =>
            fn.ensures.map(e => this.emitGuardedClause(e)).join(" and\n    "),
          );
          const ensParams = paramSig ? `${paramSig}, ${resName}: ${retTy}` : `${resName}: ${retTy}`;
          out.push(`  pure def ${fn.name}_ensures(${ensParams}): bool =`);
          out.push(`    ${ensStr}`);
          out.push("");
          this.emittedEnsures.push(fn.name);
          this.recordLocalCalls(fn.name, "ensures", fn.ensures);

          const resDomain = this.withRenames(paramRenames, () => this.extractResultDomain(fn));
          if (resDomain) {
            let binder = "_r";
            while (fn.params.some(p => p.name === binder || safeParamName(p.name) === binder)) binder += "_";
            const callWithR = paramCall ? `${paramCall}, ${binder}` : binder;
            out.push(`  // Nondeterministic oracle: ALL return values permitted by ${fn.name}'s LemmaScript contract`);
            out.push(`  pure def ${fn.name}_valid(${paramSig}): Set[${retTy}] =`);
            out.push(`    ${resDomain}.filter(${binder} => ${fn.name}_ensures(${callWithR}))`);
            out.push("");
            this.emittedOracles.push(fn.name);

            if (!this.emittedPureFns.has(fn.name) && candidates.includes(fn) && !this.relational.has(fn.name)) {
              const witness = this.unproven.has(fn.name) ? this.probe : undefined;
              if (!witness) this.selectors.push(fn.name);
              out.push(`  pure def ${fn.name}(${paramSig}): ${retTy} =`);
              const oracle = `${fn.name}_valid(${paramCall})`;
              const guarded = fn.requires.length
                ? `(if (${fn.name}_requires(${paramCall})) ${oracle} else Set())` : oracle;
              if (witness) {
                const op = witness.order === "minimum" ? "<=" : ">=";
                out.push(`    { val _candidates = ${guarded}`,
                  `      _candidates.filter(_x => _candidates.forall(_y => _x ${op} _y)).getOnlyElement() }`);
              } else {
                out.push(`    ${guarded}.getOnlyElement()`);
              }
              out.push("");
              this.emittedPureFns.add(fn.name);
            }
          }
        } catch (err) {
          const msg = err instanceof Error ? err.message : String(err);
          this.diagnostics.push({ severity: "error", fn: fn.name, section: "ensures", message: msg });
          out.push(`  // Note: ${fn.name}_ensures omitted (${msg})`);
          out.push("");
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
          message: this.relational.has(ref.callee)
            ? `Cannot use '${ref.callee}' as a scalar (${this.unproven.get(ref.callee) ?? "relational dependency"}). Use ${ref.callee}_valid or supply a defining equality.`
            : `Contract references local function '${ref.callee}', which has no non-recursive Quint lowering`,
        });
      }
    }

    return out;
  }

  emit(sourceName: string): QuintEmitResult {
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
    return {
      code: lines.join("\n"),
      moduleName: modName,
      diagnostics: [...this.diagnostics],
      emitted: {
        types: [...this.emittedTypes],
        helpers: [...this.emittedPureFns],
        requires: [...this.emittedRequires],
        ensures: [...this.emittedEnsures],
        oracles: [...this.emittedOracles],
        definitions: [...this.exact],
        folds: [...this.structural],
        selectors: [...this.selectors],
        relational: [...this.relational],
        unproven: Object.fromEntries(this.unproven),
      },
    };
  }
}

/** @internal Simulation-only witness search. Never publish these modules. */
export function emitMutationProbe(
  mod: QuintInputModule, source: string, options: QuintEmitOptions, target: string, order: "minimum" | "maximum",
): QuintEmitResult {
  return new QuintEmitter(mod, options, { target, order }).emit(source);
}

export function emitQuint(
  mod: QuintInputModule,
  sourceName: string,
  options: QuintEmitOptions = {},
): QuintEmitResult {
  return new QuintEmitter(mod, options).emit(sourceName);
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
