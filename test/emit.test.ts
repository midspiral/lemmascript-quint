import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { emitQuint, emitQuintFile, loadTypedInfo, QuintEmitError, type QuintEmitOptions } from "../src/index.js";

const QUINTET_ALLOCATOR = path.resolve("../quintet-lemmascript/src/allocator.ts");
const FOLIO_CORE = path.resolve("../folio-lemmascript/src/core.ts");
const CLI_DIST = path.resolve("dist/cli.js");

function hasQuint(): boolean {
  try {
    execFileSync("quint", ["--version"], { stdio: "ignore" });
    return true;
  } catch {
    return false;
  }
}

function withTempTs<T>(fileName: string, source: string, fn: (srcPath: string, dir: string) => T): T {
  const dir = mkdtempSync(path.join(tmpdir(), "lsq-unit-"));
  try {
    const srcPath = path.join(dir, fileName);
    writeFileSync(srcPath, source);
    return fn(srcPath, dir);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

function compileSource(fileName: string, source: string, options?: QuintEmitOptions): string {
  return withTempTs(fileName, source, (srcPath) => {
    const typed = loadTypedInfo(srcPath);
    return emitQuintFile(typed, fileName, options);
  });
}

function quintTypecheck(qnt: string, fileName: string, t?: { skip: (msg: string) => void }): void {
  if (!hasQuint()) {
    t?.skip("quint CLI not installed");
    return;
  }
  const dir = mkdtempSync(path.join(tmpdir(), "lsq-tc-"));
  try {
    const outPath = path.join(dir, fileName);
    writeFileSync(outPath, qnt);
    execFileSync("quint", ["typecheck", outPath], { stdio: "pipe" });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

// ── Negative / fail-closed edge cases (not covered by valid case studies) ──

test("strict mode fails closed with QuintEmitError and CLI removes stale artifacts on error", () => {
  withTempTs(
    "bad.ts",
    `export function bad(n: number): boolean {\n  //@ ensures forall(x, x >= 0 ==> x >= 0)\n  return true;\n}\n`,
    (srcPath, dir) => {
      const stalePath = path.join(dir, "bad.contracts.qnt");
      writeFileSync(stalePath, "// stale artifact\n");

      const typed = loadTypedInfo(srcPath);
      assert.throws(() => emitQuintFile(typed, "bad.ts"), QuintEmitError);

      const failRun = spawnSync(process.execPath, [CLI_DIST, "emit", srcPath], { encoding: "utf8" });
      assert.notEqual(failRun.status, 0);
      assert.match(failRun.stderr, /Quint contract emission failed/);
      assert.equal(existsSync(stalePath), false, "stale output must be removed on failure");

      const allowRun = spawnSync(process.execPath, [CLI_DIST, "emit", "--allow-omitted", srcPath], {
        encoding: "utf8",
      });
      assert.equal(allowRun.status, 0, allowRun.stderr);
      assert.equal(existsSync(stalePath), true);
      assert.match(readFileSync(stalePath, "utf8"), /Note: bad_ensures omitted/);
    },
  );
});

test("strict mode rejects unsupported types (real expressions, optionals) and unlowered local helpers", () => {
  assert.throws(
    () =>
      compileSource(
        "real.ts",
        `export function half(x: number): number {\n  //@ ensures \\result === x / 2.0\n  return x / 2.0;\n}\n`,
      ),
    QuintEmitError,
  );

  assert.throws(
    () =>
      compileSource(
        "opt.ts",
        `export function maybe(x: number | undefined): number {\n  //@ ensures \\result === 0\n  return 0;\n}\n`,
      ),
    QuintEmitError,
  );

  assert.throws(
    () =>
      compileSource(
        "missing-helper.ts",
        `export function helper(xs: number[]): number {\n  //@ decreases xs.length\n  if (xs.length === 0) return 0;\n  return xs[0] + helper(xs.slice(2));\n}\nexport function usesHelper(xs: number[]): number {\n  //@ ensures \\result === helper(xs)\n  return helper(xs);\n}\n`,
      ),
    (err: unknown) => err instanceof QuintEmitError && err.diagnostics.some(d => d.message.includes("helper")),
  );
});

test("include option exports only requested functions and their transitive dependencies", () => {
  const qnt = compileSource(
    "partial.ts",
    `export function okHelper(x: number): number {
  //@ ensures \\result === x + 1
  return x + 1;
}
export function exportedFn(x: number): number {
  //@ ensures \\result === okHelper(x)
  return okHelper(x);
}
export function unexportedBad(x: number): boolean {
  //@ ensures forall(y, y >= 0 ==> y >= 0)
  return true;
}
`,
    { include: ["exportedFn"] },
  );
  assert.match(qnt, /pure def okHelper\(/);
  assert.match(qnt, /pure def exportedFn_ensures\(/);
  assert.doesNotMatch(qnt, /unexportedBad/);
});

test("recursion-to-fold matchers fail closed on non-structural recursions", () => {
  withTempTs(
    "unsound.ts",
    `export function badSumSlice(xs: number[]): number {
  //@ decreases xs.length
  if (xs.length === 0) return 0;
  return xs[0] + badSumSlice(xs.slice(2));
}
export function badSumUsesLen(xs: number[]): number {
  //@ decreases xs.length
  if (xs.length === 0) return 0;
  return xs.length + badSumUsesLen(xs.slice(1));
}
export function badRepeatStep(n: number): number[] {
  //@ requires n >= 0
  //@ decreases n
  if (n === 0) return [];
  return [1, ...badRepeatStep(n - 2)];
}
export function badMapUsesRest(xs: number[]): number[] {
  //@ decreases xs.length
  if (xs.length === 0) return [];
  const h = xs[0];
  const rest = badMapUsesRest(xs.slice(1));
  if (rest.length === 0) return [h + 1, ...rest];
  return [h, ...rest];
}
export function badSliceWrongStep(xs: number[], start: number, k: number): number[] {
  //@ decreases xs.length
  if (xs.length === 0) return [];
  if (start === 0) {
    if (k === 0) return xs;
    return [9, ...badSliceWrongStep(xs.slice(1), 0, k - 2)];
  }
  return [xs[0], ...badSliceWrongStep(xs.slice(1), start - 1, k)];
}
`,
    (srcPath) => {
      const res = emitQuint(loadTypedInfo(srcPath), "unsound.ts");
      assert.deepEqual(res.emitted.helpers, []);
    },
  );
});

test("extractIntDomain preserves secondary bounds, eqVal guards, iff (<==>), and set membership (in)", (t) => {
  const qnt = compileSource(
    "bounds.ts",
    `export function multiBounds(xs: number[], lo2: number, hi2: number): boolean {
  //@ ensures \\result === forall(i, 0 <= i && lo2 <= i && i < xs.length && i <= hi2 ==> xs[i] >= 0)
  return true;
}
export function eqWithBound(xs: number[]): boolean {
  //@ ensures \\result === forall(i, i === 0 && i < xs.length ==> xs[i] >= 0)
  return true;
}
export function splitEnsuresBounds(n: number): number {
  //@ requires n >= 0
  //@ ensures 0 <= \\result
  //@ ensures \\result <= n
  return 0;
}
export function hasBoth(s: Set<number>, a: number, b: number): boolean {
  //@ ensures \\result <==> (a in s && b in s)
  return s.has(a) && s.has(b);
}
`,
  );
  assert.match(qnt, /xs\.indices\(\)\.forall\(i => \(\(\(\(lo2 <= i\)\) and \(\(i <= hi2\)\)\) implies/);
  assert.match(qnt, /Set\(0\)\.forall\(i => \(\(\(\(i < xs\.length\(\)\)\)\) implies/);
  assert.match(qnt, /pure def splitEnsuresBounds_valid\(n: int\): Set\[int\] =\s+0\.to\(n\)\.filter/);
  assert.match(qnt, /\(res iff \(a\.in\(s\) and b\.in\(s\)\)\)/);
  quintTypecheck(qnt, "bounds.contracts.qnt", t);
});

test("tight nat domains survive a leading upper bound in total guards", () => {
  const qnt = compileSource("tight.ts", String.raw`
export function bounded(n: number): number {
  //@ type \result nat
  //@ requires 0 <= n && n <= 2147483647
  //@ ensures \result <= 2147483647
  //@ ensures \result === n
  return n;
}
export function last(n: number): boolean {
  //@ requires n >= 0
  //@ ensures \result === exists(i: nat, i <= n && i === n)
  return true;
}
`);
  assert.match(qnt, /bounded_valid\(n: int\): Set\[int\] =\s+Set\(n\)\.filter/);
  assert.match(qnt, /last\(n: int\): bool =\s+Set\(n\)\.filter/);
});

test("tight nat domains survive a partial suffix or a membership constraint", () => {
  const qnt = compileSource("mixed.ts", String.raw`
export function bounded(xs: number[]): number {
  //@ type \result nat
  //@ requires xs.length > 0
  //@ ensures \result <= 2147483647
  //@ ensures \result === 0
  //@ ensures xs[\result] === xs[0]
  return 0;
}
export function keep(xs: number[]): boolean {
  //@ requires xs.length > 0
  //@ ensures \result === exists(i: nat, i <= 2147483647 && i === 0 && xs[i] > 0)
  return xs[0] > 0;
}
export function admissible(s: ReadonlySet<number>): boolean {
  //@ ensures \result ==> exists(i: nat, s.has(i) && i <= 2147483647)
  return s.has(0);
}
`);
  assert.match(qnt, /bounded_valid.*=\s+Set\(0\)\.filter/);
  assert.match(qnt, /keep\(xs: List\[int\]\): bool =\s+Set\(0\)\.filter/);
  assert.match(qnt, /s\.filter\(.*\)\.exists\(/);
});

test("non-empty literal nat upper bounds preserve tight singleton domains over calls and guarded indexing", () => {
  const qnt = compileSource("nat-nonempty.ts", String.raw`
export function weight(xs: number[]): number {
  //@ ensures \result === xs.length
  return xs.length;
}
export function totalWeight(xs: number[]): number {
  //@ type \result nat
  //@ ensures \result <= 2147483647
  //@ ensures \result === weight(xs)
  return weight(xs);
}
export function hasWeight(xs: number[]): boolean {
  //@ ensures \result === exists(i: nat, i <= 2147483647 && i === weight(xs))
  return true;
}
export function guardedHead(xs: number[]): boolean {
  //@ ensures \result === exists(i: nat, i <= 2147483647 && xs.length > 0 && i === xs[0])
  return xs.length > 0 && xs[0] >= 0;
}
export function zeroUpperCall(xs: number[]): boolean {
  //@ ensures \result === exists(i: nat, i <= 0 && i === weight(xs))
  return xs.length === 0;
}
export function emptyUpperIndex(xs: number[]): boolean {
  //@ ensures \result === exists(i: nat, i < 0 && i === xs[0])
  return false;
}
`);
  assert.match(qnt, /totalWeight_valid\(xs: List\[int\]\): Set\[int\] =\s+Set\(weight\(xs\)\)\.filter/);
  assert.match(qnt, /hasWeight\(xs: List\[int\]\): bool =\s+Set\(weight\(xs\)\)\.filter/);
  assert.match(qnt, /guardedHead\(xs: List\[int\]\): bool =\s+\(\(xs\.length\(\) > 0\) and Set\(xs\[0\]\)\.filter/);
  assert.match(qnt, /zeroUpperCall\(xs: List\[int\]\): bool =\s+Set\(weight\(xs\)\)\.filter/);
  assert.match(qnt, /emptyUpperIndex\(xs: List\[int\]\): bool =\s+0\.to\(\(0 - 1\)\)\.filter/);
});

test("domain extraction allows one partial step after a provably non-empty range and never searches past a partial conjunct", () => {
  const qnt = compileSource("nat-guards.ts", String.raw`
export function weight(xs: number[]): number {
  //@ ensures \result === xs.length
  return xs.length;
}
export function extHead(xs: number[]): number {
  //@ extern
  //@ pure
  //@ requires xs.length > 0
  //@ ensures \result === xs[0]
  return xs[0];
}
export function multiUpperWeight(xs: number[]): number {
  //@ type \result nat
  //@ ensures \result <= 2147483647
  //@ ensures \result <= 3
  //@ ensures \result === weight(xs)
  return weight(xs);
}
export function multiUpperEmpty(xs: number[]): number {
  //@ type \result nat
  //@ ensures \result <= 2147483647
  //@ ensures \result < 0
  //@ ensures \result === xs[0]
  return 0;
}
export function partialBeforeEq(xs: number[]): boolean {
  //@ ensures \result ==> forall(i: nat, i <= 1 && xs[i] > 0 && i === 0 ==> i >= 0)
  return false;
}
export function partialBeforeMembership(xs: number[], s: ReadonlySet<number>): boolean {
  //@ ensures \result ==> forall(i: nat, i <= 1 && xs[i] > 0 && s.has(i) ==> i >= 0)
  return false;
}
export function partialBeforeDisj(xs: number[]): boolean {
  //@ ensures \result ==> forall(i: nat, i <= 1 && xs[i] > 0 && (i === 0 || i === 1) ==> i >= 0)
  return false;
}
export function guardedExternSplit(xs: number[]): number {
  //@ extern
  //@ pure
  //@ ensures xs.length > 0
  //@ ensures \result === xs[0]
  return 0;
}
export function guardedExternBounded(xs: number[]): number {
  //@ extern
  //@ pure
  //@ type \result nat
  //@ ensures \result <= 3
  //@ ensures xs.length > 0
  //@ ensures \result === extHead(xs)
  return 0;
}
export function useGuardedExterns(xs: number[]): number {
  //@ ensures \result === guardedExternSplit(xs) + guardedExternBounded(xs)
  return guardedExternSplit(xs) + guardedExternBounded(xs);
}
export function natUpperThenSet(s: ReadonlySet<number>): boolean {
  //@ ensures \result === exists(i: nat, i <= 2147483647 && s.has(i))
  return s.has(0);
}
export function natUpperThenMapGetSet(m: ReadonlyMap<number, ReadonlySet<number>>, k: number): boolean {
  //@ ensures \result === exists(i: nat, i <= 2147483647 && m.has(k) && m.get(k).has(i))
  return m.has(k);
}
export function natUpperThenDisj(): number {
  //@ type \result nat
  //@ ensures \result <= 2147483647
  //@ ensures \result === 0 || \result === 2
  return 0;
}
export function natUpperThenExplicitRange(xs: number[]): number {
  //@ type \result nat
  //@ ensures \result <= 2147483647
  //@ ensures 0 <= \result && \result < xs.length
  return 0;
}
export function natUpperThenSymbolicRange(n: number): number {
  //@ type \result nat
  //@ ensures \result <= 2147483647
  //@ ensures 0 <= \result && \result <= n
  return 0;
}
`);
  assert.match(qnt, /multiUpperWeight_valid\(xs: List\[int\]\): Set\[int\] =\s+Set\(weight\(xs\)\)\.filter/);
  assert.match(qnt, /multiUpperEmpty_valid\(xs: List\[int\]\): Set\[int\] =\s+0\.to\(\(0 - 1\)\)\.filter/);
  assert.match(qnt, /partialBeforeEq_ensures[\s\S]*?0\.to\(1\)\.filter\(_nat => _nat >= 0\)\.forall\(i =>/);
  assert.match(qnt, /partialBeforeMembership_ensures[\s\S]*?0\.to\(1\)\.filter\(_nat => _nat >= 0\)\.forall\(i =>/);
  assert.match(qnt, /partialBeforeDisj_ensures[\s\S]*?0\.to\(1\)\.filter\(_nat => _nat >= 0\)\.forall\(i =>/);
  assert.doesNotMatch(qnt, /guardedExternSplit_valid/);
  assert.match(qnt, /guardedExternBounded_valid\(model_extHead:.*?\): Set\[int\] =\s+0\.to\(3\)\.filter/);
  assert.match(qnt, /natUpperThenSet\(s: Set\[int\]\): bool =\s+s\.filter\(_nat => _nat >= 0\)\.exists\(/);
  assert.match(qnt, /natUpperThenMapGetSet\(m: int -> Set\[int\], k: int\): bool =\s+\(\(k\)\.in\(m\.keys\(\)\) and m\.get\(k\)\.filter\(_nat => _nat >= 0\)\.exists\(/);
  assert.match(qnt, /natUpperThenDisj_valid: Set\[int\] =\s+Set\(0\)\.union\(Set\(2\)\)\.filter/);
  assert.match(qnt, /natUpperThenExplicitRange_valid\(xs: List\[int\]\): Set\[int\] =\s+xs\.indices\(\)\.filter/);
  assert.match(qnt, /natUpperThenSymbolicRange_valid\(n: int\): Set\[int\] =\s+0\.to\(n\)\.filter/);
});

// ── Real case-study integration checks (source of truth) ─────

test("emits Quintet allocator.ts via lsc info --typed --bodies and passes quint typecheck", (t) => {
  if (!existsSync(QUINTET_ALLOCATOR)) {
    t.skip("quintet-lemmascript sibling checkout not present");
    return;
  }
  const typed = loadTypedInfo(QUINTET_ALLOCATOR);
  const res = emitQuint(typed, "allocator.ts");
  assert.equal(res.diagnostics.length, 0);
  assert.ok(res.emitted.helpers.includes("countFree"));
  assert.ok(res.emitted.helpers.includes("holdBlock"));
  assert.ok(res.emitted.helpers.includes("confirmSeats"));
  assert.ok(res.emitted.helpers.includes("releaseSeats"));
  assert.ok(res.emitted.oracles.includes("findContiguous"));
  assert.ok(res.emitted.oracles.includes("pickNextWaitlisted"));
  assert.ok(!res.emitted.helpers.includes("findContiguous"));
  assert.deepEqual(res.emitted.parameters.pickNextWaitlisted_valid, ["findContiguous"]);
  assert.doesNotMatch(res.code, /\.fold\(-1/);
  quintTypecheck(res.code, "allocator.contracts.qnt", t);
});

test("emits Folio core.ts (including record spreads) via lsc info --typed and passes quint typecheck", (t) => {
  if (!existsSync(FOLIO_CORE)) {
    t.skip("folio-lemmascript sibling checkout not present");
    return;
  }
  const typed = loadTypedInfo(FOLIO_CORE, { bodies: false });
  const qnt = emitQuintFile(typed, "core.ts");
  assert.match(qnt, /pure def mergeCell_ensures\(/);
  assert.match(qnt, /\{ \.\.\.c, text: text, textClock: clock, textActor: actor \}/);
  assert.match(qnt, /\{ \.\.\.c, deleted: true \}/);
  quintTypecheck(qnt, "core.contracts.qnt", t);
});
