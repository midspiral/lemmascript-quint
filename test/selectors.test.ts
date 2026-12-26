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

test("relational composition preserves both actual calls, nesting and equal arguments", () => {
  const typed = fixture(weak + String.raw`
export function diff(x: number, y: number): number {
  //@ ensures \result === mirror(x) - pick(y)
  return mirror(x) - pick(y);
}
export function twice(x: number): number {
  //@ ensures \result === pick(x) + pick(x)
  return pick(x) + pick(x);
}
export function nested(x: number): number {
  //@ ensures \result === pick(pick(x)) - pick(x)
  return pick(pick(x)) - pick(x);
}
`);
  const code = emitQuintFile(typed, "sample.ts");
  assert.doesNotMatch(code, /pure def (pick|mirror|diff|twice|nested)\(/);
  assert.doesNotMatch(code, /fold\(-1/);
  check(code, `
    run actualTest = 0.in(mirror_valid(0)) and 1.in(mirror_valid(1))
    run relationTest = mirror_ensures(0, 1) and not(mirror_ensures(0, 2))
    run equalTest = diff_valid(1, 1) == Set(0)
    run gridTest = (-10).to(10).forall(x => (-10).to(10).forall(y =>
      diff_valid(x, y) == (if (x == y) Set(0) else Set(-1, 0, 1))))
    run distinctTest = diff_valid(0, 1) == Set(-1, 0, 1)
    run repeatedTest = twice_valid(9) == Set(0, 2)
    run nestedTest = nested_valid(0) == Set(-1, 0)
  `);
});

test("exact definitions remain scalar and unproved calls in lazy contexts fail closed", () => {
  const exact = fixture(weak.replace("0 <= \\result && \\result <= 1", "\\result === (n === 0 ? 0 : 1)"));
  check(emitQuintFile(exact, "sample.ts"), "run exactTest = mirror(0) == 0 and mirror_valid(1) == Set(1)");
  const lazy = fixture(weak.replace("\\result === pick(n)", "\\result === (n > 0 ? pick(n) : 0)"));
  assert.throws(() => emitQuintFile(lazy, "sample.ts"), /mirror.*Unsupported relational context conditional/);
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

test("missing Dafny cannot create scalar evidence, even for forward references", () => {
  const typed = fixture(weak + String.raw`
export function guard(n: number): number {
  //@ requires mirror(n) >= 0
  //@ ensures \result === n
  return n;
}
`);
  typed.functions.reverse();
  const saved = process.env.PATH;
  try {
    process.env.PATH = "";
    assert.throws(() => emitQuintFile(typed, "sample.ts"), /guard \(requires\).*mirror.*mirror_valid/);
    const res = emitQuint(typed, "sample.ts", { include: ["mirror"] });
    assert.deepEqual(res.emitted.selectors, []);
    assert.match(res.code, /pure def mirror_valid/);
  } finally {
    process.env.PATH = saved;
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
