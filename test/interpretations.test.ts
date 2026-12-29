import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { emitQuint, emitQuintFile, loadTypedInfo } from "../src/index.js";

function hasQuint(): boolean {
  try {
    execFileSync("quint", ["--version"], { stdio: "ignore" });
    return true;
  } catch {
    return false;
  }
}

function runQuintTest(cwd: string, qntFile: string, t?: { skip: (msg: string) => void }): string {
  if (!hasQuint()) {
    t?.skip("quint CLI not installed");
    return "";
  }
  return execFileSync(
    "quint",
    ["test", qntFile, "--backend=typescript", "--seed=0x42"],
    { cwd, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] },
  );
}

test("unlowered contract leaves an explicit, shared interpretation parameter in all callers", (t) => {
  const cwd = mkdtempSync(path.join(tmpdir(), "lq-choice-"));
  try {
    const src = path.join(cwd, "choice.ts");
    writeFileSync(src, String.raw`
export function pick(n: number): number {
  //@ ensures 0 <= \result && \result <= 1
  return n === 0 ? 0 : 1;
}
export function mirror(n: number): number {
  //@ ensures \result === pick(n)
  return pick(n);
}
export function delta(n: number): number {
  //@ ensures \result === pick(n) - pick(n)
  return pick(n) - pick(n);
}
export function relay(n: number): number {
  //@ ensures \result === mirror(n)
  return mirror(n);
}
`);
    const typed = loadTypedInfo(src, { bodies: true });
    // Reverse declaration order to verify parameter propagation is order-independent.
    typed.functions.reverse();
    const { code, emitted, diagnostics } = emitQuint(typed, "choice.ts");
    assert.deepEqual(diagnostics, []);
    assert.ok(!emitted.helpers.includes("pick"));
    assert.ok(emitted.oracles.includes("pick"));
    assert.deepEqual(emitted.parameters.mirror, ["pick"]);
    assert.deepEqual(emitted.parameters.delta, ["pick"]);
    assert.deepEqual(emitted.parameters.relay_valid, ["pick"]);
    assert.doesNotMatch(code, /pure def pick\(|\.fold\(-1/);

    writeFileSync(path.join(cwd, "choice.contracts.qnt"), code);
    writeFileSync(path.join(cwd, "laws.qnt"), `module laws {
  import choice_contracts.* from "./choice.contracts"

  pure val inputs = Set(0, 1)
  pure val bits = Set(0, 1)
  pure val choices = inputs.setOfMaps(bits).filter(tab =>
    inputs.forall(n => tab.get(n).in(pick_valid(n))))

  pure def actual(n: int): int = if (n == 0) 0 else 1

  run concreteTest =
    mirror_valid(actual, 0) == Set(0) and
    mirror_valid(actual, 1) == Set(1) and
    not(mirror_ensures(actual, 0, 1))

  run coverageTest =
    choices.size() == 4 and inputs.forall(n =>
      choices.map(tab => mirror(x => tab.get(x), n)) == pick_valid(n))

  run correlationTest =
    choices.forall(tab => inputs.forall(n =>
      delta_valid(x => tab.get(x), n) == Set(0)))

  run transitiveTest =
    choices.forall(tab => inputs.forall(n =>
      relay_valid(x => tab.get(x), n) == Set(tab.get(n))))

  pure def invalid(n: int): int = 2
  run incompatiblePolicyTest =
    mirror(invalid, 0) == 2 and not(invalid(0).in(pick_valid(0)))
}
`);
    const out = runQuintTest(cwd, "laws.qnt", t);
    if (out) assert.match(out, /5 passing/);

    if (hasQuint()) {
      writeFileSync(path.join(cwd, "policies.qnt"), `module policies {
  import choice_contracts.* from "./choice.contracts"
  var policy: int -> int
  var n: int
  var answer: int
  pure val inputs = Set(0, 1)
  pure val bits = Set(0, 1)
  action init = {
    nondet table = inputs.setOfMaps(bits).oneOf()
    all {
      policy' = table,
      n' = 0,
      answer' = mirror(x => table.get(x), 0),
    }
  }
  action step = {
    nondet i = inputs.oneOf()
    all {
      policy' = policy,
      n' = i,
      answer' = relay(x => policy.get(x), i),
    }
  }
  val Consistent =
    inputs.forall(i => policy.get(i).in(pick_valid(i))) and
    answer == policy.get(n) and
    delta(x => policy.get(x), n) == 0
}
`);
      execFileSync(
        "quint",
        [
          "run",
          "policies.qnt",
          "--backend=typescript",
          "--invariant=Consistent",
          "--max-samples=40",
          "--max-steps=8",
          "--seed=0x42",
        ],
        { cwd, stdio: "pipe" },
      );
    }
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
});

test("defined pure function vs contract oracle: reversed structural fold preserves oracle while changing scalar meaning", (t) => {
  const cwd = mkdtempSync(path.join(tmpdir(), "lq-rev-"));
  try {
    const origSrc = path.join(cwd, "orig.ts");
    const revSrc = path.join(cwd, "rev.ts");

    writeFileSync(origSrc, String.raw`
export function countBit(xs: number[]): number {
  //@ decreases xs.length
  //@ ensures 0 <= \result && \result <= xs.length
  if (xs.length === 0) return 0;
  return (xs[0] === 1 ? 1 : 0) + countBit(xs.slice(1));
}
export function mirror(xs: number[]): number {
  //@ ensures \result === countBit(xs)
  return countBit(xs);
}
`);
    writeFileSync(revSrc, String.raw`
export function countBit(xs: number[]): number {
  //@ decreases xs.length
  //@ ensures 0 <= \result && \result <= xs.length
  if (xs.length === 0) return 0;
  return (xs[0] === 0 ? 1 : 0) + countBit(xs.slice(1));
}
export function mirror(xs: number[]): number {
  //@ ensures \result === countBit(xs)
  return countBit(xs);
}
`);

    const origRes = emitQuint(loadTypedInfo(origSrc, { bodies: true }), "orig.ts");
    const revRes = emitQuint(loadTypedInfo(revSrc, { bodies: true }), "rev.ts");
    assert.deepEqual(origRes.diagnostics, []);
    assert.deepEqual(revRes.diagnostics, []);
    assert.ok(origRes.emitted.helpers.includes("countBit"));
    assert.ok(revRes.emitted.helpers.includes("countBit"));
    assert.deepEqual(origRes.emitted.parameters, {});
    assert.deepEqual(revRes.emitted.parameters, {});

    writeFileSync(path.join(cwd, "orig.contracts.qnt"), origRes.code);
    writeFileSync(path.join(cwd, "rev.contracts.qnt"), revRes.code);
    writeFileSync(path.join(cwd, "compare.qnt"), `module compare {
  import orig_contracts as Orig from "./orig.contracts"
  import rev_contracts as Rev from "./rev.contracts"

  run meaningVsOracleTest =
    Orig::countBit([1]) == 1 and
    Orig::countBit_valid([1]) == Set(0, 1) and
    Orig::mirror([1]) == 1 and
    Orig::mirror_valid([1]) == Set(1) and
    Rev::countBit([1]) == 0 and
    Rev::countBit_valid([1]) == Set(0, 1) and
    Rev::mirror([1]) == 0 and
    Rev::mirror_valid([1]) == Set(0)
}
`);
    const out = runQuintTest(cwd, "compare.qnt", t);
    if (out) assert.match(out, /1 passing/);
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
});

test("abstract //@ extern pure functions are parameterized and unused cross-file imports stay omitted", (t) => {
  const cwd = mkdtempSync(path.join(tmpdir(), "lq-extern-"));
  try {
    writeFileSync(path.join(cwd, "helper_mod.ts"), String.raw`
export function unusedImported(x: number): number {
  //@ ensures \result >= 0
  return x >= 0 ? x : -x;
}
`);
    const src = path.join(cwd, "abs.ts");
    writeFileSync(src, String.raw`
import { unusedImported } from "./helper_mod";

export function extPick(n: number): number {
  //@ extern
  //@ pure
  //@ ensures 0 <= \result && \result <= 1
  return 0;
}

export function extOpen(n: number): number {
  //@ extern
  //@ pure
  return 0;
}

export function useExt(n: number): number {
  //@ ensures \result === extPick(n) + extOpen(n)
  return extPick(n) + extOpen(n);
}

export function bodyOnlyImport(n: number): number {
  //@ ensures \result >= 0
  return unusedImported(n);
}
`);
    const res = emitQuint(loadTypedInfo(src, { bodies: true }), "abs.ts");
    assert.deepEqual(res.diagnostics, []);
    assert.ok(res.emitted.oracles.includes("extPick"));
    assert.ok(!res.emitted.ensures.includes("unusedImported"));
    assert.doesNotMatch(res.code, /unusedImported/);
    assert.deepEqual(res.emitted.parameters.useExt, ["extOpen", "extPick"]);
    assert.deepEqual(res.emitted.parameters.useExt_valid, ["extOpen", "extPick"]);

    writeFileSync(path.join(cwd, "abs.contracts.qnt"), res.code);
    writeFileSync(path.join(cwd, "abs_test.qnt"), `module abs_test {
  import abs_contracts.* from "./abs.contracts"
  run externTest =
    extPick_valid(0) == Set(0, 1) and
    useExt(n => n + 10, n => 1, 2) == 13 and
    useExt_valid(n => n + 10, n => 1, 2) == Set(13)
}
`);
    const out = runQuintTest(cwd, "abs_test.qnt", t);
    if (out) assert.match(out, /1 passing/);
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
});

test("0-ary functions, non-int unlowered contracts, parameter collision avoidance, and fold-body dependencies", (t) => {
  const cwd = mkdtempSync(path.join(tmpdir(), "lq-poly-"));
  try {
    const src = path.join(cwd, "poly.ts");
    writeFileSync(src, String.raw`
export interface Box {
  v: number;
}

export function seed(): number {
  //@ ensures 0 <= \result && \result <= 1
  return 0;
}

export function zero(): number {
  //@ ensures \result === 0
  return 0;
}

export function doubleSeed(): number {
  //@ ensures \result === seed() + seed() + zero()
  return seed() + seed() + zero();
}

export function chooseBox(n: number): Box {
  //@ ensures \result.v === n || \result.v === n + 1
  return { v: n };
}

export function readBox(n: number): number {
  //@ ensures \result === chooseBox(n).v
  return chooseBox(n).v;
}

export function decide(n: number): boolean {
  //@ ensures n > 0 ==> \result
  return true;
}

export function flip(n: number): boolean {
  //@ ensures \result === !decide(n)
  return !decide(n);
}

export function score(x: number): number {
  //@ ensures 0 <= \result && \result <= 1
  return x > 0 ? 1 : 0;
}

export function countGood(xs: number[]): number {
  //@ decreases xs.length
  if (xs.length === 0) return 0;
  return score(xs[0]) + countGood(xs.slice(1));
}

export function collides(model_seed: number): number {
  //@ ensures \result === seed() + model_seed
  return seed() + model_seed;
}
`);
    const typed = loadTypedInfo(src, { bodies: true });
    const fullRes = emitQuint(typed, "poly.ts");
    assert.deepEqual(fullRes.diagnostics, []);
    assert.deepEqual(fullRes.emitted.parameters.doubleSeed, ["seed"]);
    assert.deepEqual(fullRes.emitted.parameters.readBox, ["chooseBox"]);
    assert.deepEqual(fullRes.emitted.parameters.flip, ["decide"]);
    assert.deepEqual(fullRes.emitted.parameters.countGood, ["score"]);
    assert.match(fullRes.code, /pure def seed_valid: Set\[int\] =/);
    assert.match(fullRes.code, /pure def zero: int =/);
    assert.match(fullRes.code, /pure def collides\(model_seed_: int, model_seed: int\): int =/);

    // Verify `--include=countGood` follows calls inside the structural fold body.
    const incRes = emitQuint(typed, "poly.ts", { include: ["countGood"] });
    assert.deepEqual(incRes.diagnostics, []);
    assert.ok(incRes.emitted.helpers.includes("countGood"));
    assert.ok(incRes.emitted.oracles.includes("score"));
    assert.deepEqual(incRes.emitted.parameters.countGood, ["score"]);

    writeFileSync(path.join(cwd, "poly.contracts.qnt"), fullRes.code);
    writeFileSync(path.join(cwd, "poly_test.qnt"), `module poly_test {
  import poly_contracts.* from "./poly.contracts"

  run zeroAryAndTypesTest =
    seed_valid == Set(0, 1) and
    zero == 0 and
    doubleSeed(1) == 2 and
    doubleSeed_valid(1) == Set(2) and
    readBox(n => { v: n + 1 }, 5) == 6 and
    chooseBox_ensures(5, { v: 6 }) and
    decide_valid(0) == Set(true, false) and
    decide_valid(1) == Set(true) and
    flip(n => true, 0) == false and
    countGood(x => if (x > 0) 1 else 0, [-1, 2, 0, 5]) == 2 and
    collides(1, 10) == 11
}
`);
    const out = runQuintTest(cwd, "poly_test.qnt", t);
    if (out) assert.match(out, /1 passing/);
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
});

test("capture-free result naming avoids quantifier binders and _r parameter shadowing", (t) => {
  const cwd = mkdtempSync(path.join(tmpdir(), "lq-capture-"));
  try {
    const src = path.join(cwd, "capture.ts");
    writeFileSync(src, String.raw`
export function rank(n: number): number {
  //@ ensures 1 <= \result && \result <= 2
  //@ ensures forall(res, 1 <= res && res <= 1 ==> \result === res)
  return 1;
}

export function rankNested(res: number, _r: number): number {
  //@ ensures 1 <= \result && \result <= 2
  //@ ensures exists(_res, 0 <= _res && _res <= 0 && \result === _res + 1)
  return 1;
}
`);
    const qnt = emitQuintFile(loadTypedInfo(src, { bodies: true }), "capture.ts");
    assert.match(qnt, /pure def rank_ensures\(n: int, _res: int\): bool =/);
    assert.match(qnt, /pure def rankNested_ensures\(res: int, _r: int, _res0: int\): bool =/);
    assert.match(qnt, /filter\(_r0 => rankNested_ensures\(res, _r, _r0\)\)/);

    writeFileSync(path.join(cwd, "capture.contracts.qnt"), qnt);
    writeFileSync(path.join(cwd, "capture_test.qnt"), `module capture_test {
  import capture_contracts.* from "./capture.contracts"
  run noCaptureTest =
    rank_valid(0) == Set(1) and
    rankNested_valid(2, 2) == Set(1)
}
`);
    const out = runQuintTest(cwd, "capture_test.qnt", t);
    if (out) assert.match(out, /1 passing/);
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
});

test("extractIntDomain keeps point equalities inside established quantifier ranges on empty arrays", (t) => {
  const cwd = mkdtempSync(path.join(tmpdir(), "lq-empty-range-"));
  try {
    const src = path.join(cwd, "last.ts");
    writeFileSync(src, String.raw`
export function lastIndex(xs: number[]): number {
  //@ requires xs.length > 0
  //@ ensures 0 <= \result && \result < xs.length
  return xs.length - 1;
}

export function lastOrZero(xs: number[]): number {
  //@ ensures 0 <= \result && \result <= 1
  //@ ensures xs.length === 0 ==> \result === 0
  //@ ensures forall(i, 0 <= i && i < xs.length && i === lastIndex(xs) ==> \result === xs[i])
  return xs.length === 0 ? 0 : xs[lastIndex(xs)];
}
`);
    const res = emitQuint(loadTypedInfo(src, { bodies: true }), "last.ts");
    assert.deepEqual(res.diagnostics, []);
    assert.deepEqual(res.emitted.parameters.lastOrZero_valid, ["lastIndex"]);
    assert.match(res.code, /xs\.indices\(\)\.forall\(i => \(\(\(\(i == model_lastIndex\(xs\)\)\)\) implies/);

    writeFileSync(path.join(cwd, "last.contracts.qnt"), res.code);
    writeFileSync(path.join(cwd, "last_test.qnt"), `module last_test {
  import last_contracts.* from "./last.contracts"

  // Throws if evaluated on an empty list (exercises empty-range vacuity).
  pure def strictLastIdx(xs: List[int]): int =
    (if (xs.length() > 0) Set(xs.length() - 1) else Set()).getOnlyElement()

  run emptyRangeTest =
    lastOrZero_valid(strictLastIdx, []) == Set(0) and
    lastOrZero_valid(strictLastIdx, [0, 1]) == Set(1)
}
`);
    const out = runQuintTest(cwd, "last_test.qnt", t);
    if (out) assert.match(out, /1 passing/);
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
});

test("candidate enumeration guards candidate-dependent partial calls and indexing while leaving input-only helpers untouched", (t) => {
  const cwd = mkdtempSync(path.join(tmpdir(), "lq-guard-"));
  try {
    const src = path.join(cwd, "guard.ts");
    writeFileSync(src, String.raw`
export function readAt(xs: number[], i: number): number {
  //@ requires 0 <= i && i < xs.length
  //@ ensures \result === xs[i]
  return xs[i];
}

export function first(xs: number[]): number {
  //@ requires xs.length > 0
  //@ ensures -1 <= \result && \result <= xs.length
  //@ ensures readAt(xs, \result) === xs[0]
  return 0;
}

export function firstDirect(xs: number[]): number {
  //@ requires xs.length > 0
  //@ ensures -1 <= \result && \result <= xs.length
  //@ ensures xs[\result] === xs[0]
  return 0;
}

export function one(i: number): number {
  //@ requires i === 1
  //@ ensures 1 <= \result && \result <= 1
  return 1;
}

export function pickNotZero(n: number): number {
  //@ ensures 0 <= \result && \result <= 1
  //@ ensures !(one(\result) === 0)
  return 1;
}

export function pickImpliesOr(n: number): number {
  //@ ensures 0 <= \result && \result <= 1
  //@ ensures \result === 1 ==> one(\result) === 1
  //@ ensures \result === 0 || one(\result) === 1
  return 1;
}

// Partial callee whose requires itself references an unlowered function.
export function threshold(): number {
  //@ ensures 1 <= \result && \result <= 2
  return 1;
}

export function aboveThreshold(x: number): number {
  //@ requires x >= threshold()
  //@ ensures \result === x
  return x;
}

export function pickAbove(): number {
  //@ ensures 0 <= \result && \result <= 2
  //@ ensures aboveThreshold(\result) >= 0
  return 2;
}

// Input-only partial call in a boolean helper (charmdec/waymark pattern): must stay unguarded.
export function firstIsPos(xs: number[]): boolean {
  //@ requires xs.length > 0
  //@ ensures \result === (readAt(xs, 0) > 0)
  return readAt(xs, 0) > 0;
}

export function pickDivisor(): number {
  //@ ensures 0 <= \result && \result <= 3
  //@ ensures 6 % \result === 0
  return 2;
}

export function pickKey(m: ReadonlyMap<number, number>): number {
  //@ requires m.has(1)
  //@ ensures 0 <= \result && \result <= 2
  //@ ensures m.get(\result) === 42
  return 1;
}

// Raft-style computeCommitIndex pattern: partial callee inside result-bounded quantifier.
export function canCommit(log: number[], currentTerm: number, currentCommit: number, idx: number): boolean {
  //@ requires 0 <= currentCommit && 1 <= idx && idx <= log.length
  //@ ensures \result === (idx > currentCommit && log[idx - 1] === currentTerm)
  return idx > currentCommit && log[idx - 1] === currentTerm;
}

export function computeCommit(log: number[], currentTerm: number, currentCommit: number): number {
  //@ requires 0 <= currentCommit && currentCommit <= log.length
  //@ ensures currentCommit <= \result && \result <= log.length
  //@ ensures \result > currentCommit ==> canCommit(log, currentTerm, currentCommit, \result)
  //@ ensures forall(k, \result + 1 <= k && k <= log.length ==> !canCommit(log, currentTerm, currentCommit, k))
  let best = currentCommit;
  for (let i = currentCommit + 1; i <= log.length; i++) {
    if (canCommit(log, currentTerm, currentCommit, i)) best = i;
  }
  return best;
}
`);
    const res = emitQuint(loadTypedInfo(src, { bodies: true }), "guard.ts");
    assert.deepEqual(res.diagnostics, []);
    // Input-only boolean helper must NOT receive a spurious readAt_requires guard.
    assert.match(res.code, /pure def firstIsPos_ensures\(xs: List\[int\], res: bool\): bool =\n    \(\(res == \(readAt\(xs, 0\) > 0\)\)\)/);
    // Transitive model parameter through callee_requires must be threaded into pickAbove_valid.
    assert.deepEqual(res.emitted.parameters.aboveThreshold_requires, ["threshold"]);
    assert.deepEqual(res.emitted.parameters.pickAbove_ensures, ["threshold"]);
    assert.deepEqual(res.emitted.parameters.pickAbove_valid, ["threshold"]);

    writeFileSync(path.join(cwd, "guard.contracts.qnt"), res.code);
    writeFileSync(path.join(cwd, "guard_test.qnt"), `module guard_test {
  import guard_contracts.* from "./guard.contracts"

  // Throws if evaluated outside one_requires(i).
  pure def strictOne(i: int): int =
    (if (one_requires(i)) one_valid(i) else Set()).getOnlyElement()

  run partialCandidateGuardTest =
    first_valid([10]) == Set(0) and
    not(first_ensures([10], -1)) and
    firstDirect_valid([10]) == Set(0) and
    pickNotZero_valid(strictOne, 0) == Set(1) and
    pickImpliesOr_valid(strictOne, 0) == Set(0, 1) and
    pickAbove_valid(1) == Set(1, 2) and
    pickAbove_valid(2) == Set(2) and
    pickDivisor_valid == Set(1, 2, 3) and
    pickKey_valid(Map(1 -> 42)) == Set(1) and
    firstIsPos_valid([5]) == Set(true) and
    computeCommit_valid([1, 2, 2], 2, 0) == Set(3) and
    computeCommit_valid([1, 1], 2, 0) == Set(0)
}
`);
    const out = runQuintTest(cwd, "guard_test.qnt", t);
    if (out) assert.match(out, /1 passing/);
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
});
