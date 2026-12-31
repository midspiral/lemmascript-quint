/**
 * Hygienic Quint expression IR and scope-aware renderer.
 *
 * Separates lexical binding from printable identifier assignment:
 *   - Every local variable (def parameter, model_<fn>, \result, lambda/quantifier
 *     binder, or block `val`) is represented by a unique `Binder` identity.
 *   - Local variable references (`var` / binder calls) are explicitly distinct
 *     from module-level references (`global` / global calls).
 *   - Printable names are assigned once at render time, avoiding Quint reserved
 *     words (including `_`), all free global symbols referenced in the
 *     definition, and all lexically enclosing bound names.
 *
 * See DESIGN_BINDING.md for the full rationale.
 */

/**
 * Quint keywords, primitive types, wildcard `_`, and built-in operator names
 * (which Quint's name collector rejects with QNT101 if bound as parameters,
 * lambdas, or local `val`s).
 */
export const QUINT_RESERVED = new Set([
  // Keywords, literals, primitive types, and wildcard
  "all", "any", "if", "else", "match", "val", "var", "def", "pure", "action",
  "temporal", "run", "type", "const", "module", "import", "export", "from",
  "as", "assume", "nondet", "true", "false", "result", "int", "bool", "str", "_",
  // Quint built-in operator names (QNT101 if redefined)
  "not", "and", "or", "iff", "implies", "exists", "forall", "in", "union",
  "contains", "fold", "intersect", "exclude", "subseteq", "map", "applyTo",
  "filter", "powerset", "flatten", "allLists", "allListsUpTo", "getOnlyElement",
  "chooseSome", "oneOf", "isFinite", "size", "get", "put", "keys", "mapBy",
  "setToMap", "setOfMaps", "set", "setBy", "fields", "with", "tuples", "append",
  "concat", "head", "tail", "length", "nth", "indices", "replaceAt", "slice",
  "select", "foldl", "foldr", "to", "always", "eventually", "next", "then",
  "expect", "reps", "fail", "assert", "orKeep", "mustChange", "enabled",
  "weakFair", "strongFair", "leadsTo", "Bool", "Int", "Nat", "Set", "Map",
  "List", "Tup", "Rec", "range", "igt", "ilt", "igte", "ilte", "iadd", "isub",
  "iuminus", "imul", "idiv", "imod", "ipow", "actionAll", "actionAny", "field",
  "fieldNames", "item", "assign", "of", "eq", "neq", "ite", "cross",
  "difference", "matchVariant", "variant",
]);

export interface Binder {
  readonly id: number;
  readonly hint: string;
  readonly ty?: string;
  readonly collisionStyle?: "suffix" | "prefix-underscore";
  readonly avoid?: ReadonlySet<string>;
}

export class BinderFactory {
  private nextId = 1;

  create(
    hint: string,
    opts?: {
      ty?: string;
      collisionStyle?: "suffix" | "prefix-underscore";
      avoid?: ReadonlySet<string>;
    },
  ): Binder {
    return {
      id: this.nextId++,
      hint,
      ...(opts?.ty !== undefined ? { ty: opts.ty } : {}),
      ...(opts?.collisionStyle !== undefined ? { collisionStyle: opts.collisionStyle } : {}),
      ...(opts?.avoid !== undefined ? { avoid: new Set(opts.avoid) } : {}),
    };
  }
}

export type QCallTarget =
  | { readonly kind: "global"; readonly name: string }
  | { readonly kind: "binder"; readonly binder: Binder }
  | { readonly kind: "expr"; readonly expr: QExpr };

export interface QLet {
  readonly binder: Binder;
  readonly value: QExpr;
}

export interface QRecordField {
  readonly name: string;
  readonly value: QExpr;
}

/**
 * Immutable Quint expression AST. Every constructor snapshots its collection
 * arguments so later mutations to caller-owned arrays or sets cannot alter
 * previously constructed expressions.
 */
export type QExpr =
  | { readonly kind: "var"; readonly binder: Binder }
  | { readonly kind: "global"; readonly name: string }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "int"; readonly value: string }
  | { readonly kind: "str"; readonly value: string }
  | { readonly kind: "paren"; readonly expr: QExpr }
  | { readonly kind: "unop"; readonly op: "not" | "-"; readonly expr: QExpr }
  | { readonly kind: "binop"; readonly op: string; readonly left: QExpr; readonly right: QExpr; readonly parens?: boolean }
  | { readonly kind: "join"; readonly op: string; readonly parts: readonly QExpr[]; readonly parens?: boolean }
  | { readonly kind: "if"; readonly cond: QExpr; readonly then: QExpr; readonly else: QExpr; readonly parens?: boolean; readonly multilineIndent?: number }
  | { readonly kind: "index"; readonly obj: QExpr; readonly idx: QExpr }
  | { readonly kind: "field"; readonly obj: QExpr; readonly field: string }
  | { readonly kind: "call"; readonly callee: QCallTarget; readonly args: readonly QExpr[] }
  | { readonly kind: "method"; readonly receiver: QExpr; readonly method: string; readonly args: readonly QExpr[]; readonly newlineDotIndent?: number; readonly newlineArgsIndent?: number }
  | { readonly kind: "lambda"; readonly params: readonly Binder[]; readonly body: QExpr; readonly newlineBodyIndent?: number; readonly closeIndent?: number }
  | { readonly kind: "list"; readonly elems: readonly QExpr[] }
  | { readonly kind: "tuple"; readonly elems: readonly QExpr[]; readonly multilineIndent?: number }
  | { readonly kind: "record"; readonly fields: readonly QRecordField[]; readonly spread?: QExpr; readonly multilineIndent?: number }
  | { readonly kind: "block"; readonly lets: readonly QLet[]; readonly result: QExpr; readonly indent?: number };

export const qVar = (binder: Binder): QExpr => ({ kind: "var", binder });
export const qGlobal = (name: string): QExpr => ({ kind: "global", name });
export const qBool = (value: boolean): QExpr => ({ kind: "bool", value });
export const qInt = (value: string | number | bigint): QExpr => ({ kind: "int", value: String(value) });
export const qStr = (value: string): QExpr => ({ kind: "str", value });
export const qParen = (expr: QExpr): QExpr => ({ kind: "paren", expr });
export const qUnop = (op: "not" | "-", expr: QExpr): QExpr => ({ kind: "unop", op, expr });
export const qBinop = (op: string, left: QExpr, right: QExpr, parens = true): QExpr =>
  ({ kind: "binop", op, left, right, parens });
export const qJoin = (op: string, parts: readonly QExpr[], parens = false): QExpr =>
  ({ kind: "join", op, parts: [...parts], parens });
export const qIf = (
  cond: QExpr,
  thenExpr: QExpr,
  elseExpr: QExpr,
  parens = true,
  multilineIndent?: number,
): QExpr => ({
  kind: "if",
  cond,
  then: thenExpr,
  else: elseExpr,
  parens,
  ...(multilineIndent !== undefined ? { multilineIndent } : {}),
});
export const qIndex = (obj: QExpr, idx: QExpr): QExpr => ({ kind: "index", obj, idx });
export const qField = (obj: QExpr, field: string): QExpr => ({ kind: "field", obj, field });
export const qCallGlobal = (name: string, args: readonly QExpr[]): QExpr =>
  ({ kind: "call", callee: { kind: "global", name }, args: [...args] });
export const qCallBinder = (binder: Binder, args: readonly QExpr[]): QExpr =>
  ({ kind: "call", callee: { kind: "binder", binder }, args: [...args] });
export const qCallExpr = (expr: QExpr, args: readonly QExpr[]): QExpr =>
  ({ kind: "call", callee: { kind: "expr", expr }, args: [...args] });
export const qMethod = (
  receiver: QExpr,
  method: string,
  args: readonly QExpr[],
  opts?: { newlineDotIndent?: number; newlineArgsIndent?: number },
): QExpr => ({
  kind: "method",
  receiver,
  method,
  args: [...args],
  ...(opts?.newlineDotIndent !== undefined ? { newlineDotIndent: opts.newlineDotIndent } : {}),
  ...(opts?.newlineArgsIndent !== undefined ? { newlineArgsIndent: opts.newlineArgsIndent } : {}),
});
export const qLambda = (
  params: readonly Binder[],
  body: QExpr,
  newlineBodyIndent?: number,
  closeIndent?: number,
): QExpr => ({
  kind: "lambda",
  params: [...params],
  body,
  ...(newlineBodyIndent !== undefined ? { newlineBodyIndent } : {}),
  ...(closeIndent !== undefined ? { closeIndent } : {}),
});
export const qList = (elems: readonly QExpr[]): QExpr => ({ kind: "list", elems: [...elems] });
export const qTuple = (elems: readonly QExpr[], multilineIndent?: number): QExpr => ({
  kind: "tuple",
  elems: [...elems],
  ...(multilineIndent !== undefined ? { multilineIndent } : {}),
});
export const qRecord = (
  fields: readonly QRecordField[],
  spread?: QExpr,
  multilineIndent?: number,
): QExpr => ({
  kind: "record",
  fields: fields.map(f => ({ name: f.name, value: f.value })),
  ...(spread !== undefined ? { spread } : {}),
  ...(multilineIndent !== undefined ? { multilineIndent } : {}),
});
export const qBlock = (lets: readonly QLet[], result: QExpr, indent = 6): QExpr =>
  ({ kind: "block", lets: lets.map(l => ({ binder: l.binder, value: l.value })), result, indent });

/** Convert a source hint into a valid, non-reserved Quint identifier base. */
export function sanitizeBinderHint(hint: string): string {
  if (hint === "item") return "_item";
  const cleaned = hint.replace(/[^A-Za-z0-9_]/g, "_");
  if (!cleaned || cleaned === "_") return "_v";
  const prefixed = /^[0-9]/.test(cleaned) ? `_${cleaned}` : cleaned;
  return QUINT_RESERVED.has(prefixed) ? `_${prefixed}` : prefixed;
}

/** Unwrap outer grouping parentheses on a `QExpr`. */
export function unwrapQParen(e: QExpr): QExpr {
  let cur = e;
  while (cur.kind === "paren") cur = cur.expr;
  return cur;
}

/**
 * Structural equality on `QExpr` trees (up to outer `paren` wrappers).
 * Local variables compare by unique `Binder.id`, so equality is immune to
 * lexical shadowing. Conservative (`false`) on `lambda` and `block`.
 */
export function qExprEqual(rawA: QExpr, rawB: QExpr): boolean {
  const a = unwrapQParen(rawA);
  const b = unwrapQParen(rawB);
  if (a === b) return true;
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case "var":
      return a.binder.id === (b as typeof a).binder.id;
    case "global":
      return a.name === (b as typeof a).name;
    case "bool":
      return a.value === (b as typeof a).value;
    case "int":
      return a.value === (b as typeof a).value;
    case "str":
      return a.value === (b as typeof a).value;
    case "unop": {
      const bb = b as typeof a;
      return a.op === bb.op && qExprEqual(a.expr, bb.expr);
    }
    case "binop": {
      const bb = b as typeof a;
      return a.op === bb.op && qExprEqual(a.left, bb.left) && qExprEqual(a.right, bb.right);
    }
    case "join": {
      const bb = b as typeof a;
      return (
        a.op === bb.op &&
        a.parts.length === bb.parts.length &&
        a.parts.every((p, i) => qExprEqual(p, bb.parts[i]))
      );
    }
    case "if": {
      const bb = b as typeof a;
      return qExprEqual(a.cond, bb.cond) && qExprEqual(a.then, bb.then) && qExprEqual(a.else, bb.else);
    }
    case "index": {
      const bb = b as typeof a;
      return qExprEqual(a.obj, bb.obj) && qExprEqual(a.idx, bb.idx);
    }
    case "field": {
      const bb = b as typeof a;
      return a.field === bb.field && qExprEqual(a.obj, bb.obj);
    }
    case "call": {
      const bb = b as typeof a;
      if (a.args.length !== bb.args.length || a.callee.kind !== bb.callee.kind) return false;
      if (a.callee.kind === "global") {
        if (a.callee.name !== (bb.callee as typeof a.callee).name) return false;
      } else if (a.callee.kind === "binder") {
        if (a.callee.binder.id !== (bb.callee as typeof a.callee).binder.id) return false;
      } else if (!qExprEqual(a.callee.expr, (bb.callee as typeof a.callee).expr)) {
        return false;
      }
      return a.args.every((arg, i) => qExprEqual(arg, bb.args[i]));
    }
    case "method": {
      const bb = b as typeof a;
      return (
        a.method === bb.method &&
        a.args.length === bb.args.length &&
        qExprEqual(a.receiver, bb.receiver) &&
        a.args.every((arg, i) => qExprEqual(arg, bb.args[i]))
      );
    }
    case "list":
    case "tuple": {
      const bb = b as typeof a;
      return a.elems.length === bb.elems.length && a.elems.every((el, i) => qExprEqual(el, bb.elems[i]));
    }
    case "record": {
      const bb = b as typeof a;
      if (Boolean(a.spread) !== Boolean(bb.spread)) return false;
      if (a.spread && bb.spread && !qExprEqual(a.spread, bb.spread)) return false;
      return (
        a.fields.length === bb.fields.length &&
        a.fields.every((f, i) => f.name === bb.fields[i].name && qExprEqual(f.value, bb.fields[i].value))
      );
    }
    case "paren":
    case "lambda":
    case "block":
      return false;
  }
}

/** Collect every module-level symbol name referenced anywhere in `exprs`. */
export function collectFreeGlobals(exprs: readonly QExpr[]): Set<string> {
  const globals = new Set<string>();
  const walk = (e: QExpr): void => {
    switch (e.kind) {
      case "var":
      case "bool":
      case "int":
      case "str":
        return;
      case "global":
        globals.add(e.name);
        return;
      case "paren":
      case "unop":
        walk(e.expr);
        return;
      case "binop":
        walk(e.left);
        walk(e.right);
        return;
      case "join":
        for (const p of e.parts) walk(p);
        return;
      case "if":
        walk(e.cond);
        walk(e.then);
        walk(e.else);
        return;
      case "index":
        walk(e.obj);
        walk(e.idx);
        return;
      case "field":
        walk(e.obj);
        return;
      case "call":
        if (e.callee.kind === "global") globals.add(e.callee.name);
        else if (e.callee.kind === "expr") walk(e.callee.expr);
        for (const a of e.args) walk(a);
        return;
      case "method":
        walk(e.receiver);
        for (const a of e.args) walk(a);
        return;
      case "lambda":
        walk(e.body);
        return;
      case "list":
      case "tuple":
        for (const el of e.elems) walk(el);
        return;
      case "record":
        if (e.spread) walk(e.spread);
        for (const f of e.fields) walk(f.value);
        return;
      case "block":
        for (const l of e.lets) walk(l.value);
        walk(e.result);
        return;
    }
  };
  for (const expr of exprs) walk(expr);
  return globals;
}

class RenderContext {
  private readonly assigned = new Map<number, string>();
  private readonly inScope = new Set<string>();
  private readonly forbidden: Set<string>;

  constructor(forbidden: Iterable<string>) {
    this.forbidden = new Set<string>(QUINT_RESERVED);
    for (const name of forbidden) this.forbidden.add(name);
  }

  private pickName(binder: Binder): string {
    const base = sanitizeBinderHint(binder.hint);
    const taken = (cand: string): boolean =>
      this.forbidden.has(cand) ||
      this.inScope.has(cand) ||
      QUINT_RESERVED.has(cand) ||
      Boolean(binder.avoid?.has(cand));
    if (!taken(base)) return base;
    if (binder.collisionStyle === "prefix-underscore") {
      let cand = `_${base}`;
      while (taken(cand)) cand = `_${cand}`;
      return cand;
    }
    for (let i = 0; ; i++) {
      const cand = `${base}${i}`;
      if (!taken(cand)) return cand;
    }
  }

  bind(binder: Binder): string {
    const name = this.pickName(binder);
    this.assigned.set(binder.id, name);
    this.inScope.add(name);
    return name;
  }

  unbind(binder: Binder, name: string): void {
    this.assigned.delete(binder.id);
    this.inScope.delete(name);
  }

  lookup(binder: Binder): string {
    const name = this.assigned.get(binder.id);
    if (name === undefined) {
      throw new Error(`Unbound Quint binder '${binder.hint}' (#${binder.id})`);
    }
    return name;
  }

  render(e: QExpr): string {
    switch (e.kind) {
      case "var":
        return this.lookup(e.binder);
      case "global":
        return e.name;
      case "bool":
        return e.value ? "true" : "false";
      case "int":
        return e.value;
      case "str":
        return JSON.stringify(e.value);
      case "paren":
        return `(${this.render(e.expr)})`;
      case "unop": {
        const inner = this.render(e.expr);
        return e.op === "not" ? `not(${inner})` : `(-${inner})`;
      }
      case "binop": {
        const s = `${this.render(e.left)} ${e.op} ${this.render(e.right)}`;
        return e.parens === false ? s : `(${s})`;
      }
      case "join": {
        const s = e.parts.map(p => this.render(p)).join(e.op);
        return e.parens ? `(${s})` : s;
      }
      case "if": {
        if (e.multilineIndent !== undefined) {
          const pad = " ".repeat(e.multilineIndent);
          const closePad = " ".repeat(Math.max(0, e.multilineIndent - 2));
          return `if (${this.render(e.cond)})\n${pad}${this.render(e.then)}\n${closePad}else ${this.render(e.else)}`;
        }
        const s = `if (${this.render(e.cond)}) ${this.render(e.then)} else ${this.render(e.else)}`;
        return e.parens === false ? s : `(${s})`;
      }
      case "index":
        return `${this.render(e.obj)}[${this.render(e.idx)}]`;
      case "field":
        return `${this.render(e.obj)}.${e.field}`;
      case "call": {
        const args = e.args.map(a => this.render(a)).join(", ");
        if (e.callee.kind === "global") {
          return `${e.callee.name}(${args})`;
        }
        if (e.callee.kind === "binder") {
          return `${this.lookup(e.callee.binder)}(${args})`;
        }
        return `${this.render(e.callee.expr)}(${args})`;
      }
      case "method": {
        const recv = this.render(e.receiver);
        const dot =
          e.newlineDotIndent !== undefined
            ? `\n${" ".repeat(e.newlineDotIndent)}.`
            : ".";
        if (e.newlineArgsIndent !== undefined) {
          const pad = " ".repeat(e.newlineArgsIndent);
          const closePad = " ".repeat(Math.max(0, e.newlineArgsIndent - 2));
          const args = e.args.map(a => this.render(a)).join(`,\n${pad}`);
          return `${recv}${dot}${e.method}(\n${pad}${args}\n${closePad})`;
        }
        const args = e.args.map(a => this.render(a)).join(", ");
        return `${recv}${dot}${e.method}(${args})`;
      }
      case "lambda": {
        const bound: { binder: Binder; name: string }[] = [];
        for (const p of e.params) {
          bound.push({ binder: p, name: this.bind(p) });
        }
        try {
          const head =
            bound.length === 1
              ? bound[0].name
              : `(${bound.map(b => b.name).join(", ")})`;
          if (e.newlineBodyIndent !== undefined) {
            const close = e.closeIndent !== undefined ? `\n${" ".repeat(e.closeIndent)}` : "";
            return `${head} =>\n${" ".repeat(e.newlineBodyIndent)}${this.render(e.body)}${close}`;
          }
          return `${head} => ${this.render(e.body)}`;
        } finally {
          for (let i = bound.length - 1; i >= 0; i--) {
            this.unbind(bound[i].binder, bound[i].name);
          }
        }
      }
      case "list":
        return `[${e.elems.map(el => this.render(el)).join(", ")}]`;
      case "tuple": {
        if (e.multilineIndent !== undefined) {
          const pad = " ".repeat(e.multilineIndent);
          const closePad = " ".repeat(Math.max(0, e.multilineIndent - 2));
          return `(\n${e.elems.map(el => `${pad}${this.render(el)}`).join(",\n")}\n${closePad})`;
        }
        return `(${e.elems.map(el => this.render(el)).join(", ")})`;
      }
      case "record": {
        if (e.multilineIndent !== undefined) {
          const pad = " ".repeat(e.multilineIndent);
          const closePad = " ".repeat(Math.max(0, e.multilineIndent - 2));
          const lines = e.fields.map(
            (f, i) => `${pad}${f.name}: ${this.render(f.value)}${i < e.fields.length - 1 ? "," : ""}`,
          );
          return `{\n${lines.join("\n")}\n${closePad}}`;
        }
        if (e.spread) {
          const base = this.render(e.spread);
          if (e.fields.length === 0) return base;
          const fs = e.fields.map(f => `${f.name}: ${this.render(f.value)}`).join(", ");
          return `{ ...${base}, ${fs} }`;
        }
        const fs = e.fields.map(f => `${f.name}: ${this.render(f.value)}`).join(", ");
        return `{ ${fs} }`;
      }
      case "block": {
        const indent = e.indent ?? 6;
        const pad = " ".repeat(indent);
        const closePad = " ".repeat(Math.max(0, indent - 2));
        const bound: { binder: Binder; name: string }[] = [];
        const lines: string[] = [];
        try {
          for (const l of e.lets) {
            const valStr = this.render(l.value);
            const name = this.bind(l.binder);
            bound.push({ binder: l.binder, name });
            lines.push(`${pad}val ${name} = ${valStr}`);
          }
          lines.push(`${pad}${this.render(e.result)}`);
          return `{\n${lines.join("\n")}\n${closePad}}`;
        } finally {
          for (let i = bound.length - 1; i >= 0; i--) {
            this.unbind(bound[i].binder, bound[i].name);
          }
        }
      }
    }
  }
}

export interface RenderedDef {
  paramSig: string;
  body: string;
  clauses: string[];
  paramNames: Map<number, string>;
}

/**
 * Render one or more top-level clause expressions under a single hygienic parameter
 * scope. Guarantees no parameter or nested binder collides with Quint reserved words,
 * any free global referenced in `clauses`, any `extraForbidden` symbol, or any
 * enclosing binder.
 */
export function renderScopedBody(
  params: readonly Binder[],
  clauses: readonly QExpr[],
  opts?: { extraForbidden?: Iterable<string>; clauseJoiner?: string },
): RenderedDef {
  const forbidden = collectFreeGlobals(clauses);
  if (opts?.extraForbidden) {
    for (const name of opts.extraForbidden) forbidden.add(name);
  }
  const ctx = new RenderContext(forbidden);
  const paramNames = new Map<number, string>();
  const sigParts: string[] = [];
  for (const p of params) {
    const name = ctx.bind(p);
    paramNames.set(p.id, name);
    sigParts.push(p.ty !== undefined ? `${name}: ${p.ty}` : name);
  }
  const renderedClauses = clauses.map(c => ctx.render(c));
  const joiner = opts?.clauseJoiner ?? " and ";
  return {
    paramSig: sigParts.join(", "),
    body: renderedClauses.join(joiner),
    clauses: renderedClauses,
    paramNames,
  };
}

/** Render a standalone `pure def` / `pure val` declaration hygienically. */
export function renderPureDef(spec: {
  kind?: "def" | "val";
  name: string;
  params: readonly Binder[];
  retTy: string;
  clauses: readonly QExpr[];
  clauseJoiner?: string;
  extraForbidden?: Iterable<string>;
  inlineBody?: boolean;
}): { code: string; rendered: RenderedDef } {
  const rendered = renderScopedBody(spec.params, spec.clauses, {
    extraForbidden: spec.extraForbidden,
    clauseJoiner: spec.clauseJoiner,
  });
  const kw = spec.kind === "val" && spec.params.length === 0 ? "val" : "def";
  const head =
    spec.params.length > 0
      ? `  pure ${kw} ${spec.name}(${rendered.paramSig}): ${spec.retTy} =`
      : `  pure ${kw} ${spec.name}: ${spec.retTy} =`;
  const code = spec.inlineBody ? `${head} ${rendered.body}` : `${head}\n    ${rendered.body}`;
  return { code, rendered };
}
