import { test, type TestContext } from "node:test";
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { emitQuint, emitQuintFile, loadTypedInfo, mutateContracts } from "../src/index.js";

function fixture(t: TestContext, source: string) {
  const cwd = mkdtempSync(path.join(tmpdir(), "lq-interp-"));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const src = path.join(cwd, "item.ts");
  writeFileSync(src, "//@ backend dafny\n" + source);
  return { cwd, src };
}

function checkOracle(t: TestContext, source: string, checks: string) {
  if (spawnSync("quint", ["--version"]).status !== 0) return t.skip("Quint unavailable");
  const { cwd, src } = fixture(t, source);
  const qnt = emitQuintFile(loadTypedInfo(src, { bodies: true }), "item.ts");
  writeFileSync(path.join(cwd, "item.contracts.qnt"), qnt);
  writeFileSync(path.join(cwd, "probe.qnt"),
    'module probe {\n  import item_contracts.* from "./item.contracts"\n' + checks + '\n}\n');
  execFileSync("quint", ["test", "probe.qnt", "--backend=typescript", "--seed=0x42"],
    { cwd, stdio: "inherit" });
}

test("an early point equality protects a later partial upper bound", t => {
  checkOracle(t, String.raw`
export function choose(xs: number[]): number {
  //@ verify
  //@ ensures -1 <= \result && \result < xs.length
  //@ ensures forall(i, i === \result && 0 <= i && i < xs[\result] ==> xs[i] === 42)
  return -1;
}
`, `
  run sentinelTest = choose_valid([]) == Set(-1)
`);
});

test("a guard before the quantifier domain protects its construction and preconditions", t => {
  checkOracle(t, String.raw`
export function lastIndex(xs: number[]): number {
  //@ verify
  //@ requires xs.length > 0
  //@ ensures \result === xs.length - 1
  return xs.length - 1;
}
export function endsZero(xs: number[]): boolean {
  //@ verify
  //@ ensures xs.length === 0 ==> \result
  //@ ensures \result ==> forall(i, xs.length > 0 && i === lastIndex(xs) ==> xs[i] === 0)
  return xs.length === 0 || xs[xs.length - 1] === 0;
}
export function endsPositive(xs: number[]): boolean {
  //@ verify
  //@ ensures !\result ==> !exists(i, xs.length > 0 && i === lastIndex(xs) && xs[i] > 0)
  return xs.length > 0 && xs[xs.length - 1] > 0;
}
export function endsZeroWithBound(xs: number[]): boolean {
  //@ verify
  //@ ensures xs.length === 0 ==> \result
  //@ ensures \result ==> forall(i, 0 <= i && xs.length > 0 && i === lastIndex(xs) ==> xs[i] === 0)
  return xs.length === 0 || xs[xs.length - 1] === 0;
}
export function endsPositiveWithBound(xs: number[]): boolean {
  //@ verify
  //@ ensures !\result ==> !exists(i, 0 <= i && xs.length > 0 && i === lastIndex(xs) && xs[i] > 0)
  return xs.length > 0 && xs[xs.length - 1] > 0;
}
`, `
  run emptyTest =
    endsZero_valid([]) == Set(true) and
    endsPositive_valid([]) == Set(false, true) and
    endsZeroWithBound_valid([]) == Set(true) and
    endsPositiveWithBound_valid([]) == Set(false, true)
  run nonemptyTest =
    endsZero_valid([3]) == Set(false) and
    endsZero_valid([0]) == Set(true, false) and
    endsPositive_valid([3]) == Set(true) and
    endsZeroWithBound_valid([3]) == Set(false) and
    endsZeroWithBound_valid([0]) == Set(true, false) and
    endsPositiveWithBound_valid([3]) == Set(true)
`);
});

test("a candidate can control whether an input-only partial call executes", t => {
  checkOracle(t, String.raw`
export function readAt(xs: number[], i: number): number {
  //@ extern
  //@ requires 0 <= i && i < xs.length
  //@ ensures \result === xs[i]
  return xs[i];
}
export function allowed(xs: number[]): boolean {
  //@ verify
  //@ ensures \result ==> readAt(xs, 0) === 42
  return false;
}
`, `
  pure def readZero(xs: List[int], i: int): int = if (readAt_requires(xs,i)) xs[i] else 0
  pure def readAnswer(xs: List[int], i: int): int = if (readAt_requires(xs,i)) xs[i] else 42
  run definednessTest =
    allowed_valid(readZero, []) == Set(false) and
    allowed_valid(readAnswer, []) == Set(false) and
    allowed_valid(readAnswer, [42]) == Set(true, false)
`);
});

test("a fold over independent havoc calls cannot use a shared pure model", t => {
  const { src } = fixture(t, String.raw`
export function toss(x: number): boolean {
  //@ verify
  //@ ensures \result || !\result
  //@ havoc
  const b: boolean = Math.random() > 0.5;
  return b;
}
export function count(xs: number[]): number {
  //@ verify
  //@ decreases xs.length
  if (xs.length === 0) return 0;
  return (toss(xs[0]) ? 1 : 0) + count(xs.slice(1));
}
`);
  const typed = loadTypedInfo(src, { bodies: true });
  assert.equal(typed.functions.find(f => f.name === "toss")?.isPure, false);
  const { emitted, diagnostics } = emitQuint(typed, "item.ts");
  // On [7, 7] the true count can be 1. A single toss(7) interpretation forbids it.
  assert.ok(!emitted.helpers.includes("count") || diagnostics.some(d => d.severity === "error"),
    "strict emission must omit or reject the impure fold");
});

test("mutation cannot silently rebind a pick interpretation to offset", t => {
  if (spawnSync("quint", ["--version"]).status !== 0) return t.skip("Quint unavailable");
  const { cwd, src } = fixture(t, String.raw`
// A helper without model parameters can share its name with an Object method.
export function hasOwnProperty(n: number): boolean {
  //@ ensures \result === (n > 0)
  return n > 0;
}
export function pick(n: number): number {
  //@ ensures 10 <= \result && \result <= 11
  return 10;
}
export function offset(n: number): number {
  //@ ensures 0 <= \result && \result <= 1
  //@ ensures \result === pick(n) - 10
  return pick(n) - 10;
}
export function wrap(n: number): number {
  //@ ensures \result === offset(n)
  return offset(n);
}
`);
  writeFileSync(path.join(cwd, "probe.qnt"), `module probe {
  import item_contracts.* from "./item.contracts"
  pure def modelPick(n: int): int = 10
  var x: int
  action init = x' = 0
  action step = x' = wrap(modelPick, 1)
  val Inv = 0 <= x and x <= 1
}`);
  const report = mutateContracts({ cwd, sourcePath: src, specPath: "probe.qnt",
    main: "probe", invariant: "Inv", functions: ["offset"], maxSamples: 4, maxSteps: 3 });
  assert.ok(report.baselineOk, report.baselineError);
  const equality = report.results.find(r => r.clausePreview.includes("model_pick"));
  assert.ok(equality, "missing equality mutant");
  assert.notEqual(equality.status, "killed", "the remaining bounds still force offset to 0 or 1");
});
