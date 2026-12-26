import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import type { TExpr, TypedFnInfo } from "./typed-info.js";

// Prove at most one result. Inputs and uninterpreted observations (field reads,
// indexing, pure calls) are arbitrary lemma parameters, shared between both
// copies of the postcondition. This deliberately forgets implementation facts.
// Only generated names and whitelisted operators reach the verifier.
const operators = new Map(["+", "-", "*", "<", "<=", ">", ">=", "==", "!=", "&&", "||", "==>", "<==>"]
  .map(op => [op, op] as const));
operators.set("===", "==");
operators.set("!==", "!=");

function obligation(fn: TypedFnInfo, id: string): string {
  const params = new Map<string, { name: string; type: string }>();
  const declare = (key: string, type: string) => {
    const signature = JSON.stringify([key, type]);
    if (!params.has(signature)) params.set(signature, { name: "p" + params.size, type });
    return params.get(signature)!.name;
  };
  const scalar = (e: TExpr) => e.ty?.kind === "bool" ? "bool" : "int";
  function render(e: TExpr, result: string, scope = new Map<string, string>()): string {
    const sub = (x: unknown) => render(x as TExpr, result, scope);
    const observe = (name: string, args: TExpr[]) => {
      const type = scalar(e);
      const key = JSON.stringify([name, args.map(a => a.ty), e.ty]);
      if (!args.length) return declare(key, type);
      const f = declare(key, "(" + args.map(scalar).join(", ") + ") -> " + type);
      return f + "(" + args.map(sub).join(", ") + ")";
    };
    switch (e.kind) {
      case "var":
        if (e.name === "\\result") return result;
        return scope.get(String(e.name)) ?? declare("var:" + e.name, scalar(e));
      case "num":
        if (!Number.isSafeInteger(e.value)) break;
        return String(e.value);
      case "bool": return e.value ? "true" : "false";
      case "str": return declare("str:" + e.value, "int");
      case "unop":
        if (e.op === "!" || e.op === "-") return "(" + e.op + sub(e.expr) + ")";
        break;
      case "binop": {
        const op = operators.get(String(e.op));
        if (op) return "(" + sub(e.left) + " " + op + " " + sub(e.right) + ")";
        break;
      }
      case "conditional": return "(if " + sub(e.cond) + " then " + sub(e.then) + " else " + sub(e.else) + ")";
      case "index": return observe("index", [e.obj, e.idx] as TExpr[]);
      case "field": return observe("field:" + e.field, [e.obj as TExpr]);
      case "call": {
        const callee = e.fn as TExpr;
        if (callee.kind === "var") return observe("call:" + callee.name, e.args as TExpr[]);
        if (callee.kind === "field" && callee.field === "has") {
          return observe("has", [callee.obj as TExpr, ...e.args as TExpr[]]);
        }
        break;
      }
      case "forall":
      case "exists": {
        if ((e.varTy as { kind: string }).kind !== "int" || scope.has(String(e.var))) break;
        const v = "i" + scope.size;
        const body = render(e.body as TExpr, result, new Map(scope).set(String(e.var), v));
        return "(" + e.kind + " " + v + ": int :: " + body + ")";
      }
    }
    throw new Error("unsupported uniqueness expression: " + e.kind);
  }

  const hypotheses = [
    ...fn.requires.map(e => render(e, "a")),
    ...["a", "b"].flatMap(r => fn.ensures.map(e => render(e, r))),
  ];
  const args = ["a: int", "b: int"];
  for (const { name, type } of params.values()) args.push(name + ": " + type);
  return "lemma " + id + "(" + args.join(", ") + ")\n" +
    hypotheses.map(h => "  requires " + h).join("\n") + "\n  ensures a == b\n{}\n";
}

// One isolated Dafny process per emission, including each mutated module.
// A timeout, missing verifier, unsupported IR or missing result grants no proof.
export function checkUniqueness(candidates: TypedFnInfo[]): Map<string, string> {
  const unproven = new Map<string, string>();
  const lemmas = new Map<string, string>();
  const sources: string[] = [];
  for (const fn of candidates) {
    const id = "Selector" + lemmas.size;
    try {
      sources.push(obligation(fn, id));
      lemmas.set(id, fn.name);
      unproven.set(fn.name, "uniqueness not established by Dafny");
    } catch (err) {
      unproven.set(fn.name, (err as Error).message);
    }
  }
  if (!sources.length) return unproven;
  const cwd = mkdtempSync(path.join(tmpdir(), "lsq-unique-"));
  try {
    writeFileSync(path.join(cwd, "selectors.dfy"), sources.join("\n"));
    const run = spawnSync("dafny", ["verify", "selectors.dfy", "--log-format:json", "--allow-warnings",
      "--verification-time-limit", "5", "--cores", "2"], { cwd, encoding: "utf8", timeout: 30000 });
    if (run.error || run.signal) {
      for (const name of lemmas.values()) unproven.set(name, run.error?.message ?? "Dafny interrupted");
      return unproven;
    }
    // Dafny 4.11 prints the JSON report after plain-text diagnostics. A batch
    // may include both verified lemmas and counterexamples.
    const line = run.stdout.split(/\r?\n/).find(l => l.startsWith('{"verificationResults":'));
    if (!line) return unproven;
    type Result = { name: string; outcome: string };
    let results: Result[];
    try {
      results = JSON.parse(line).verificationResults;
      if (!Array.isArray(results) || !results.every(r => typeof r?.name === "string")) return unproven;
    } catch {
      return unproven;
    }
    for (const [id, name] of lemmas) {
      const checks = results.filter(r => r.name.startsWith(id + " ("));
      if (checks.some(r => r.name === id + " (correctness)") && checks.every(r => r.outcome === "Correct")) {
        unproven.delete(name);
      }
    }
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
  return unproven;
}
