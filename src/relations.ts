import type { TExpr, TypedFnInfo } from "./typed-info.js";

interface Choice {
  fn: string;
  args: string[];
  variable: string;
  domain: string;
  guards: string[];
}

// Compose finite oracles inside a single exact equality. Inline dependent
// definitions so that pick(x) and mirror(x) see the same choice, even when
// x is written differently. Reject lazy contexts instead of evaluating a
// potentially undefined branch. No selector is exported for this result.
export function relationalDomain(
  fn: TypedFnInfo,
  definitions: Map<string, TExpr>,
  functions: Map<string, TypedFnInfo>,
  relational: Set<string>,
  emit: (expr: TExpr) => string,
): string {
  const choices: Choice[] = [];
  const leadingGuards: string[] = [];
  const seenGuards = new Set<string>();
  const stack = new Set<string>();
  const initArgs = fn.params.map(p => emit({ kind: "var", name: p.name, ty: p.ty }));
  const reserved = new Set([...functions.keys(), ...fn.params.map(p => p.name), ...initArgs]);
  const fresh = () => {
    let name = "_choice" + choices.length;
    while (reserved.has(name)) name += "_";
    reserved.add(name);
    return name;
  };
  const addGuard = (cond: string) => {
    if (seenGuards.has(cond)) return;
    seenGuards.add(cond);
    if (choices.length === 0) leadingGuards.push(cond);
    else choices[choices.length - 1].guards.push(cond);
  };
  type Scope = Map<string, string>;
  function expand(f: TypedFnInfo, args: string[]): string {
    if (stack.has(f.name)) throw new Error("Recursive relational dependency on " + f.name);
    if (f.ensures.length !== 1 || !definitions.has(f.name)) {
      throw new Error("Relational composition requires a single defining equality for " + f.name);
    }
    stack.add(f.name);
    const scope = new Map(f.params.map((p, i) => [p.name, args[i]]));
    const result = render(definitions.get(f.name)!, scope);
    stack.delete(f.name);
    return result;
  }

  function render(e: TExpr, scope: Scope): string {
    const sub = (arg: unknown) => render(arg as TExpr, scope);
    switch (e.kind) {
      case "var": return scope.get(String(e.name)) ?? emit(e);
      case "num": case "bigint": case "str": case "bool": return emit(e);
      case "unop":
        if (e.op === "-") return "(-" + sub(e.expr) + ")";
        if (e.op === "!") return "not(" + sub(e.expr) + ")";
        break;
      case "binop": {
        const op = e.op === "===" ? "==" : e.op === "!==" ? "!=" : String(e.op);
        if (["+", "-", "*", "==", "!=", "<", "<=", ">", ">="].includes(op)) {
          return "(" + sub(e.left) + " " + op + " " + sub(e.right) + ")";
        }
        break;
      }
      case "call": {
        const target = e.fn as TExpr;
        if (target.kind !== "var") break;
        const name = String(target.name);
        const callee = functions.get(name);
        if (!callee) break;
        const args = (e.args as TExpr[]).map(sub);
        if (!relational.has(name)) {
          if (callee.requires.length > 0) addGuard(name + "_requires(" + args.join(", ") + ")");
          return name + "(" + args.join(", ") + ")";
        }
        if (definitions.has(name)) {
          if (callee.requires.length > 0) addGuard(name + "_requires(" + args.join(", ") + ")");
          return expand(callee, args);
        }
        const same = choices.filter(c => c.fn === name);
        const prior = same.find(c => c.args.every((a, i) => args[i] === a));
        if (prior) return prior.variable;
        if (callee.requires.length > 0) addGuard(name + "_requires(" + args.join(", ") + ")");
        const variable = fresh();
        let domain = name + "_valid(" + args.join(", ") + ")";
        for (const c of same) {
          const eq = args.map((a, i) => "(" + a + " == " + c.args[i] + ")").join(" and ");
          domain += ".filter(" + variable + " => ((" + eq + ") implies " + variable + " == " + c.variable + "))";
        }
        choices.push({ fn: name, args, variable, domain, guards: [] });
        return variable;
      }
    }
    throw new Error("Unsupported relational context " + e.kind + " in " + fn.name);
  }

  const result = expand(fn, initArgs);
  const last = choices.pop();
  if (!last) throw new Error("Missing finite oracle for " + fn.name);
  const filter = (c: Choice) =>
    c.guards.length === 0 ? c.domain : c.domain + ".filter(" + c.variable + " => " + c.guards.join(" and ") + ")";
  const image = result === last.variable ? filter(last) : filter(last) + ".map(" + last.variable + " => " + result + ")";
  const body = choices.reduceRight((acc, c) =>
    filter(c) + ".map(" + c.variable + " => " + acc + ").flatten()", image);
  return leadingGuards.length === 0 ? body : "(if (" + leadingGuards.join(" and ") + ") " + body + " else Set())";
}
