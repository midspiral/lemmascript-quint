import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { emitQuint, emitQuintFile, loadTypedInfo } from "../src/index.js";

const weak = String.raw`
export function pick(n: number): number {
  //@ ensures 0 <= \result && \result <= 1
  return n === 0 ? 0 : 1;
}
export function mirror(n: number): number {
  //@ ensures \result === pick(n)
  return pick(n);
}
`;

function fixture(source: string) {
  const dir = mkdtempSync(path.join(tmpdir(), "lsq-source-"));
  try {
    const file = path.join(dir, "sample.ts");
    writeFileSync(file, source);
    return loadTypedInfo(file);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

function check(code: string, tests: string, error?: RegExp) {
  const cwd = mkdtempSync(path.join(tmpdir(), "lsq-probe-"));
  try {
    writeFileSync(path.join(cwd, "sample.contracts.qnt"), code);
    writeFileSync(path.join(cwd, "probe.qnt"),
      'module probe {\n import sample_contracts.* from "./sample.contracts"\n' + tests + "\n}\n");
    const run = spawnSync("quint", ["test", "probe.qnt", "--backend=typescript", "--seed=0x42"],
      { cwd, encoding: "utf8" });
    if (run.error) throw run.error;
    const detail = run.stdout + run.stderr;
    if (error) {
      assert.notEqual(run.status, 0);
      assert.match(detail, error);
    } else {
      assert.equal(run.status, 0, detail);
      assert.match(detail, /[1-9]\d* passing/);
    }
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
}

test("a weak contract keeps its set but cannot supply a scalar to a caller", () => {
  const typed = fixture(weak);
  const code = emitQuintFile(typed, "sample.ts", { include: ["pick"] });
  assert.doesNotMatch(code, /pure def pick\(|fold\(-1/);
  check(code, "run oracleTest = pick_valid(0) == Set(0, 1)");
  assert.throws(() => emitQuintFile(typed, "sample.ts"), /mirror \(ensures\).*pick.*pick_valid/);
});

test("exact definitions remain scalar and unproved calls in lazy contexts fail closed", () => {
  const exact = fixture(weak.replace("0 <= \\result && \\result <= 1", "\\result === (n === 0 ? 0 : 1)"));
  check(emitQuintFile(exact, "sample.ts"), "run exactTest = mirror(0) == 0 and mirror_valid(1) == Set(1)");
  const lazy = fixture(weak.replace("\\result === pick(n)", "\\result === (n > 0 ? pick(n) : 0)"));
  assert.throws(() => emitQuintFile(lazy, "sample.ts"), /mirror \(ensures\).*pick.*pick_valid/);
});

test("Dafny proves bounded uniqueness, empty sets throw, removal of uniqueness drops the selector", () => {
  const typed = fixture(String.raw`
export function bounded(n: number): number {
  //@ requires n >= 0
  //@ ensures 0 <= \result && \result <= n
  //@ ensures \result >= n
  return n;
}
export function negative(n: number): number {
  //@ ensures -1 <= \result && \result <= -1
  return -1;
}
export function impossible(n: number): number {
  //@ ensures 1 <= \result && \result <= 0
  return n;
}
`);
  const result = emitQuint(typed, "sample.ts");
  assert.deepEqual(result.emitted.selectors, ["bounded", "negative", "impossible"]);
  check(result.code, "run validTest = bounded(4) == 4 and negative(0) == -1 and impossible_valid(0) == Set()");
  check(result.code, "run emptyTest = impossible(0) == -1", /getOnlyElement.*0 elements/);
  typed.functions[0].ensures.pop();
  const mutant = emitQuint(typed, "sample.ts");
  assert.doesNotMatch(mutant.code, /pure def bounded\(/);
  check(mutant.code, "run weakenedTest = bounded_valid(2) == Set(0, 1, 2)");
});

test("a proved selector can be called before its declaration, missing Dafny fails closed", () => {
  const typed = fixture(String.raw`
export function bounded(n: number): number {
  //@ ensures n <= \result && \result <= n
  return n;
}
export function guard(n: number): number {
  //@ requires bounded(n) >= 0
  //@ ensures \result === bounded(n)
  return bounded(n);
}
`);
  typed.functions.reverse();
  check(emitQuintFile(typed, "sample.ts"), "run forwardTest = guard_requires(3) and guard(3) == 3");
  const saved = process.env.PATH;
  try {
    process.env.PATH = "";
    assert.throws(() => emitQuintFile(typed, "sample.ts"), /guard \(requires\).*bounded.*bounded_valid/);
    const res = emitQuint(typed, "sample.ts", { include: ["bounded"] });
    assert.deepEqual(res.emitted.selectors, []);
    assert.deepEqual(res.emitted.relational, ["bounded"]);
    assert.match(res.code, /pure def bounded_valid/);
  } finally {
    if (saved === undefined) delete process.env.PATH;
    else process.env.PATH = saved;
  }
});

test("range proofs do not authorize an out-of-contract call", () => {
  const typed = fixture(String.raw`
export function guarded(n: number): number {
  //@ requires n === 0
  //@ ensures 0 <= \result && \result <= n
  return 0;
}
`);
  const code = emitQuintFile(typed, "sample.ts");
  check(code, "run singletonTest = guarded(0) == 0");
  check(code, "run invalidTest = guarded(1) == 0", /getOnlyElement.*0 elements/);
});

test("a relational result cannot leak into a fold or an unsupported scalar dependency", () => {
  const typed = fixture(weak + String.raw`
export function total(xs: number[]): number {
  //@ decreases xs.length
  if (xs.length === 0) return 0;
  return pick(xs[0]) + total(xs.slice(1));
}
`);
  assert.throws(() => emitQuintFile(typed, "sample.ts"), /total .*pick.*pick_valid/);
});

const partial = String.raw`//@ backend dafny
export function one(i: number): number {
  //@ verify
  //@ pure
  //@ requires i === 1
  //@ ensures i <= \result && \result <= i
  return i;
}
`;

test("nested calls cannot turn an unproved choice into a scalar", () => {
  const typed = fixture(partial + String.raw`
export function pick(n: number): number {
  //@ verify
  //@ pure
  //@ ensures 0 <= \result && \result <= 1
  return 1;
}
export function mirror(n: number): number {
  //@ verify
  //@ pure
  //@ ensures \result === one(pick(n))
  return one(pick(n));
}
`);
  assert.throws(() => emitQuintFile(typed, "sample.ts"), /mirror \(ensures\).*pick.*pick_valid/);
});

test("a candidate filter cannot assume a guarded selector accepts every candidate", () => {
  const typed = fixture(partial + String.raw`
export function pick(n: number): number {
  //@ verify
  //@ pure
  //@ ensures 0 <= \result && \result <= 1
  //@ ensures one(\result) === 1
  return 1;
}
`);
  assert.throws(() => emitQuintFile(typed, "sample.ts"), /pick \(ensures\).*one.*preconditions/);
  const code = emitQuintFile(typed, "sample.ts", { include: ["one"] });
  check(code, "run explicitTest = one_requires(1) and one(1) == 1");
});

test("candidate filters also check exact helpers with preconditions", () => {
  const typed = fixture(String.raw`//@ backend dafny
export function readAt(xs: number[], i: number): number {
  //@ verify
  //@ pure
  //@ requires 0 <= i && i < xs.length
  //@ ensures \result === xs[i]
  return xs[i];
}
export function first(xs: number[]): number {
  //@ verify
  //@ pure
  //@ requires xs.length === 1
  //@ ensures 0 <= \result && \result <= 1
  //@ ensures readAt(xs, \result) === xs[0]
  return 0;
}
`);
  assert.throws(() => emitQuintFile(typed, "sample.ts"), /first \(ensures\).*readAt.*preconditions/);
});

test("a guarded selector cannot be hoisted into an enumeration bound", () => {
  const typed = fixture(partial + String.raw`
export function limit(n: number): number {
  //@ verify
  //@ pure
  //@ ensures \result === 0 || (0 <= \result && \result <= one(n))
  return 0;
}
`);
  assert.throws(() => emitQuintFile(typed, "sample.ts"), /limit \(ensures\).*one.*preconditions/);
});

test("a quantifier named res cannot capture the selector result", () => {
  const typed = fixture(String.raw`//@ backend dafny
export function rank(xs: number[]): number {
  //@ verify
  //@ pure
  //@ requires xs.length === 1
  //@ requires xs[xs.length - 1] === 1
  //@ ensures 1 <= \result && \result <= 2
  //@ ensures (\result === 1) === forall(res, 0 <= res && res < xs.length ==> \result >= xs[res])
  return 1;
}
`);
  const result = emitQuint(typed, "sample.ts");
  assert.deepEqual(result.diagnostics, []);
  assert.deepEqual(result.emitted.selectors, ["rank"]);
  check(result.code, `
    run domainTest = rank_valid([1]) == Set(1)
    run selectorTest = rank([1]) == 1
  `);
});

test("result naming avoids both parameter and nested quantifier collisions", () => {
  const typed = fixture(String.raw`//@ backend dafny
export function rankNested(res: number, xs: number[]): number {
  //@ verify
  //@ pure
  //@ requires xs.length === 1 && xs[0] === 1
  //@ ensures 1 <= \result && \result <= 2
  //@ ensures (\result === 1) === exists(_res, 0 <= _res && _res < xs.length && \result >= xs[_res])
  return 1;
}
`);
  const result = emitQuint(typed, "sample.ts");
  assert.deepEqual(result.diagnostics, []);
  assert.deepEqual(result.emitted.selectors, ["rankNested"]);
  check(result.code, `
    run nestedDomainTest = rankNested_valid(0, [1]) == Set(1)
    run nestedSelectorTest = rankNested(0, [1]) == 1
  `);
});

test("empty quantifier range does not hoist a partial eqVal precondition", () => {
  const typed = fixture(String.raw`//@ backend dafny
export function lastIndex(xs: number[]): number {
  //@ verify
  //@ pure
  //@ requires xs.length > 0
  //@ ensures xs.length - 1 <= \result && \result <= xs.length - 1
  return xs.length - 1;
}
export function lastOrZero(xs: number[]): number {
  //@ verify
  //@ pure
  //@ requires forall(i, 0 <= i && i < xs.length ==> 0 <= xs[i] && xs[i] <= 1)
  //@ ensures 0 <= \result && \result <= 1
  //@ ensures xs.length === 0 ==> \result === 0
  //@ ensures forall(i, 0 <= i && i < xs.length && i === lastIndex(xs) ==> \result === xs[i])
  return xs.length === 0 ? 0 : xs[lastIndex(xs)];
}
`);
  const code = emitQuintFile(typed, "sample.ts");
  check(code, `
    run emptyTest = lastOrZero_valid([]) == Set(0)
    run nonemptyTest = lastOrZero_valid([0, 1]) == Set(1)
  `);
});
