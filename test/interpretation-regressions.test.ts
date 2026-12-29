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

test("nat quantifiers and nat results exclude negative integers", t => {
  checkOracle(t, String.raw`
export function impossibleIndex(xs: number[]): boolean {
  //@ ensures \result === exists(i: nat, i < 0 && i === xs[0])
  return false;
}
export function emptyGuard(xs: number[]): boolean {
  //@ ensures \result === exists(i: nat, i < 0 && xs[0] === 0 && i === 1)
  return false;
}
export function allowed(xs: number[]): boolean {
  //@ ensures \result ==> forall(i: nat, -1 <= i && i < xs.length ==> xs[i] > 0)
  return false;
}
export function hasNegative(): boolean {
  //@ ensures \result === exists(i: nat, i === -1)
  return false;
}
export function nonnegative(): boolean {
  //@ ensures \result === forall(i: nat, -1 <= i && i <= 1 ==> i >= 0)
  return true;
}
export function pick(): number {
  //@ type \result nat
  //@ ensures -1 <= \result && \result <= 1
  return 0;
}
export function pickUpperOnly(n: number): number {
  //@ type \result nat
  //@ ensures \result <= n
  return 0;
}
export function impossibleNatResult(xs: number[]): number {
  //@ type \result nat
  //@ ensures \result < 0 && \result === xs[0]
  return 0;
}
`, `
  run existsTest = hasNegative_valid == Set(false)
  run forallTest = nonnegative_valid == Set(true)
  run resultTest = pick_valid == Set(0, 1)
  run upperOnlyResultTest = pickUpperOnly_valid(2) == Set(0, 1, 2) and pickUpperOnly_valid(-1) == Set()
  run emptyNatResultTest = impossibleNatResult_valid([]) == Set()
  run emptyDomainTest = impossibleIndex_valid([]) == Set(false)
  run emptyGuardTest = emptyGuard_valid([]) == Set(false)
  run candidateGuardTest = allowed_valid([]) == Set(true, false)
`);
});

test("dropping a field equality preserves the declared nat type", t => {
  if (spawnSync("quint", ["--version"]).status !== 0) return t.skip("Quint unavailable");
  const { cwd, src } = fixture(t, String.raw`
export interface Cell {
  count: number //@ type nat
  ready: boolean
}
export function cellOf(): Cell {
  //@ ensures \result.count === 0
  //@ ensures \result.ready === true
  return { count: 0, ready: true };
}
`);
  writeFileSync(path.join(cwd, "probe.qnt"), `module probe {
  import item_contracts.* from "./item.contracts"
  var x: int
  action init = x' = 0
  action step = x' = x
  val Inv = cellOf_candidates.size() > 0 and cellOf_candidates.forall(c => c.count >= 0)
}`);
  const report = mutateContracts({ cwd, sourcePath: src, specPath: "probe.qnt",
    main: "probe", invariant: "Inv", candidates: ["cellOf"], functions: ["cellOf"],
    maxSamples: 1, maxSteps: 1 });
  assert.ok(report.baselineOk, report.baselineError);
  assert.equal(report.results.find(r => r.clauseIndex === 0)?.status, "survived");
});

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

test("guarded partial quantifier domains fail closed instead of silently dropping legal oracle results", t => {
  const cases: { name: string; source: string }[] = [
    {
      name: "partial point equality after non-bound filter and guard",
      source: String.raw`
export function firstOf(xs: number[]): number {
  //@ verify
  //@ requires xs.length > 0
  //@ ensures \result === xs[0]
  return xs[0];
}
export function check(xs: number[], skip: number): boolean {
  //@ verify
  //@ ensures \result ==> forall(i, i !== skip && xs.length > 0 && i === firstOf(xs) ==> i > 0)
  return xs.length === 0 || firstOf(xs) === skip || firstOf(xs) > 0;
}
`,
    },
    {
      name: "partial point equality after one-sided bound plus filter and guard",
      source: String.raw`
export function firstOf(xs: number[]): number {
  //@ verify
  //@ requires xs.length > 0
  //@ ensures \result === xs[0]
  return xs[0];
}
export function check(xs: number[], skip: number): boolean {
  //@ verify
  //@ ensures \result ==> forall(i, 0 <= i && i !== skip && xs.length > 0 && i === firstOf(xs) ==> i > 0)
  return xs.length === 0 || firstOf(xs) < 0 || firstOf(xs) === skip || firstOf(xs) > 0;
}
`,
    },
    {
      name: "partial domain expression inside a disjunction branch",
      source: String.raw`
export function check(xs: number[]): boolean {
  //@ verify
  //@ ensures \result ==> forall(i, (xs.length > 0 && i === xs[0]) || i === 5 ==> i >= 0)
  return xs.length === 0 || xs[0] >= 0;
}
`,
    },
    {
      name: "partial collection domain after earlier filter and map guard",
      source: String.raw`
export function check(m: ReadonlyMap<number, ReadonlySet<number>>, k: number): boolean {
  //@ verify
  //@ ensures \result ==> forall(i, i !== 0 && m.has(k) && m.get(k).has(i) ==> i > 0)
  return !m.has(k);
}
`,
    },
  ];

  for (const c of cases) {
    const { src } = fixture(t, c.source);
    const res = emitQuint(loadTypedInfo(src, { bodies: true }), "item.ts");
    assert.ok(
      res.diagnostics.some(d => d.severity === "error" && d.fn === "check"),
      `${c.name}: expected emission error rather than silently narrowing check_valid`,
    );
    assert.ok(
      !res.emitted.oracles.includes("check"),
      `${c.name}: check_valid must not be emitted when a partial domain would be hoisted`,
    );
  }
});

test("guarded partial result domain omits _valid instead of hoisting partial call, while total later domains still work", t => {
  checkOracle(t, String.raw`
export function firstOf(xs: number[]): number {
  //@ verify
  //@ requires xs.length > 0
  //@ ensures \result === xs[0]
  return xs[0];
}
export function guardedChoice(xs: number[]): number {
  //@ verify
  //@ ensures (xs.length === 0 && \result === 0) || (xs.length > 0 && \result === firstOf(xs))
  if (xs.length === 0) return 0;
  return firstOf(xs);
}
export function totalLaterDomain(xs: number[], skip: number): boolean {
  //@ verify
  //@ ensures \result ==> forall(i, i !== skip && 0 <= i && i < xs.length ==> xs[i] >= 0)
  return xs.length === 0;
}
`, `
  run emptyChecks =
    guardedChoice_ensures([], 0) and
    not(guardedChoice_ensures([], 1)) and
    totalLaterDomain_valid([], 0) == Set(true, false)
`);

  // Verify guardedChoice_valid was omitted rather than crashing on [].
  const { src } = fixture(t, String.raw`
export function firstOf(xs: number[]): number {
  //@ verify
  //@ requires xs.length > 0
  //@ ensures \result === xs[0]
  return xs[0];
}
export function guardedChoice(xs: number[]): number {
  //@ verify
  //@ ensures (xs.length === 0 && \result === 0) || (xs.length > 0 && \result === firstOf(xs))
  if (xs.length === 0) return 0;
  return firstOf(xs);
}
`);
  const res = emitQuint(loadTypedInfo(src, { bodies: true }), "item.ts");
  assert.equal(res.diagnostics.filter(d => d.severity === "error").length, 0);
  assert.ok(res.emitted.ensures.includes("guardedChoice"));
  assert.ok(!res.emitted.oracles.includes("guardedChoice"));
});

test("generated binders preserve the meaning of source parameters", t => {
  checkOracle(t, String.raw`
export function arrayHas(xs: number[], _idx: number): boolean {
  //@ ensures \result === xs.includes(_idx)
  return xs.includes(_idx);
}
export function arrayHasIn(xs: number[], _idx: number): boolean {
  //@ ensures \result === (_idx in xs)
  return xs.includes(_idx);
}
export function firstOrElse(xs: number[], _el: number): number {
  //@ decreases xs.length
  if (xs.length === 0) return _el;
  if (xs[0] > 0) return xs[0];
  return firstOrElse(xs.slice(1), _el);
}
export function firstOrElseColliding(xs: number[], _acc: number, _h: number, _hit: number): number {
  //@ decreases xs.length
  if (xs.length === 0) return _acc + _h + _hit;
  if (xs[0] > _h) return xs[0] + _acc;
  return firstOrElseColliding(xs.slice(1), _acc, _h, _hit);
}
export function sumWithCollidingParams(xs: number[], _acc: number, _el: number): number {
  //@ decreases xs.length
  if (xs.length === 0) return _acc;
  return (xs[0] + _el) + sumWithCollidingParams(xs.slice(1), _acc, _el);
}
export function repeatWithCollidingParams(n: number, _acc: number, _i: number): number[] {
  //@ requires n >= 0
  //@ decreases n
  if (n === 0) return [];
  return [_acc + _i, ...repeatWithCollidingParams(n - 1, _acc, _i)];
}
export function mapWithCollidingParams(xs: number[], _acc: number): number[] {
  //@ decreases xs.length
  if (xs.length === 0) return [];
  const h = xs[0];
  const rest = mapWithCollidingParams(xs.slice(1), _acc);
  return [h + _acc, ...rest];
}
export function sliceWithCollidingParams(xs: number[], _i: number, _acc: number, v: number): number[] {
  //@ decreases xs.length
  if (xs.length === 0) return [];
  if (_i === 0) {
    if (_acc === 0) return xs;
    return [v, ...sliceWithCollidingParams(xs.slice(1), 0, _acc - 1, v)];
  }
  return [xs[0], ...sliceWithCollidingParams(xs.slice(1), _i - 1, _acc, v)];
}
export function forallReservedShadow(xs: number[], _item: number): boolean {
  //@ ensures \result === forall(item, 0 <= item && item < xs.length ==> xs[item] === _item)
  return xs.every(x => x === _item);
}
`, `
  run includesTest = arrayHas_valid([7], 7) == Set(true) and arrayHasIn_valid([7], 7) == Set(true)
  run headTest = firstOrElse([8], 0) == 8 and firstOrElse([-1], 9) == 9
  run firstCollideTest = firstOrElseColliding([10], 2, 5, 3) == 12 and firstOrElseColliding([1], 2, 5, 3) == 10
  run sumCollideTest = sumWithCollidingParams([1, 2], 10, 5) == 23
  run repeatCollideTest = repeatWithCollidingParams(2, 3, 4) == [7, 7]
  run mapCollideTest = mapWithCollidingParams([1, 2], 10) == [11, 12]
  run sliceCollideTest = sliceWithCollidingParams([1, 2, 3], 1, 1, 9) == [1, 9, 3]
  run reservedQuantTest = forallReservedShadow_valid([4, 4], 4) == Set(true) and forallReservedShadow_valid([4, 5], 4) == Set(false)
`);
});

test("slice updates with signed arguments follow the recursive zero tests", t => {
  checkOracle(t, String.raw`
export function paint(xs: number[], start: number, k: number): number[] {
  //@ decreases xs.length
  if (xs.length === 0) return [];
  if (start === 0) {
    if (k === 0) return xs;
    return [9, ...paint(xs.slice(1), 0, k - 1)];
  }
  return [xs[0], ...paint(xs.slice(1), start - 1, k)];
}
`, `
  run negativeStartTest = paint([1, 2], -1, 2) == [1, 2] and paint([1, 2], -1, -1) == [1, 2]
  run negativeCountTest = paint([1, 2], 0, -1) == [9, 9] and paint([1, 2, 3], 1, -1) == [1, 9, 9]
  run zeroAndPosTest = paint([1, 2, 3], 1, 0) == [1, 2, 3] and paint([1, 2, 3], 1, 1) == [1, 9, 3]
`);
});

test("first-match folds only evaluate the fallback on a miss", t => {
  checkOracle(t, String.raw`
export function firstPositive(xs: number[], fallback: number[]): number {
  //@ requires (xs.length > 0 && xs[0] > 0) || fallback.length > 0
  //@ decreases xs.length
  if (xs.length === 0) return fallback[0];
  const h = xs[0];
  if (h > 0) return h;
  return firstPositive(xs.slice(1), fallback);
}
`, `
  run hitTest = firstPositive_requires([5], []) and firstPositive([5], []) == 5
  run missTest = firstPositive([-2], [3]) == 3 and firstPositive([], [4]) == 4
`);
});
