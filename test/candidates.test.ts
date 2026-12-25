import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import {
  emitQuint,
  emitQuintFile,
  loadTypedInfo,
  mutateContracts,
  QuintEmitError,
  type QuintEmitOptions,
  type TypedInfoOutput,
} from "../src/index.js";
import { emitQuintWithMetadata } from "../src/emit.js";

const FOLIO_CORE = path.resolve("../folio-lemmascript/src/core.ts");
const FOLIO_CONTRACTS = path.resolve("../folio-lemmascript/src/core.contracts.qnt");
const FOLIO_SPEC = path.resolve("../folio-lemmascript/specs/folio.qnt");
const CLI_DIST = path.resolve("dist/cli.js");

function hasQuint(): boolean {
  try {
    execFileSync("quint", ["--version"], { stdio: "ignore" });
    return true;
  } catch {
    return false;
  }
}

function withTempDir<T>(prefix: string, fn: (dir: string) => T): T {
  const dir = mkdtempSync(path.join(tmpdir(), prefix));
  try {
    return fn(dir);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

function withTempTs<T>(fileName: string, source: string, fn: (srcPath: string, dir: string) => T): T {
  return withTempDir("lsq-cand-", (dir) => {
    const srcPath = path.join(dir, fileName);
    writeFileSync(srcPath, source);
    return fn(srcPath, dir);
  });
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
  withTempDir("lsq-cand-tc-", (dir) => {
    const outPath = path.join(dir, fileName);
    writeFileSync(outPath, qnt);
    execFileSync("quint", ["typecheck", outPath], { stdio: "pipe" });
  });
}

function extractUniverseBlock(qnt: string, fnName: string): string {
  const marker = `  pure def ${fnName}_universe(`;
  const start = qnt.indexOf(marker);
  assert.notEqual(start, -1, `expected ${fnName}_universe in emitted Quint`);
  const end = qnt.indexOf("\n  }\n", start);
  assert.notEqual(end, -1, `expected closing brace for ${fnName}_universe`);
  return qnt.slice(start, end + "\n  }".length);
}

// ── Unflagged backwards compatibility & manifest behavior ────

test("unflagged emission stays unchanged and omits emitted.candidates in result and manifest", () => {
  if (!existsSync(FOLIO_CORE) || !existsSync(FOLIO_CONTRACTS)) {
    return;
  }
  const typed = loadTypedInfo(FOLIO_CORE, { bodies: false });
  const plain = emitQuint(typed, "core.ts");
  assert.equal("candidates" in plain.emitted, false, "emitted.candidates must be omitted when unused");
  assert.equal(plain.code, readFileSync(FOLIO_CONTRACTS, "utf8"), "unflagged Folio output must be byte-for-byte unchanged");
  assert.doesNotMatch(plain.code, /_universe|_candidates/);

  const withCand = emitQuint(typed, "core.ts", { candidates: ["mergeCell"] });
  assert.equal(withCand.diagnostics.length, 0);
  assert.deepEqual(withCand.emitted.candidates, ["mergeCell"]);
  assert.equal(withCand.emitted.helpers.includes("mergeCell"), false, "must emit no default selector for mergeCell");
  assert.deepEqual(withCand.emitted.oracles, plain.emitted.oracles, "existing _valid oracles must be preserved");
  assert.match(withCand.code, /pure def stampGe_valid\(/);
  assert.match(withCand.code, /pure def compatible_valid\(/);
  assert.match(withCand.code, /pure def mergeCell_universe\(/);
  assert.match(withCand.code, /pure def mergeCell_candidates\(/);

  withTempDir("lsq-manifest-", (dir) => {
    const plainOut = path.join(dir, "plain.qnt");
    const plainManifest = path.join(dir, "plain.manifest.json");
    const candOut = path.join(dir, "cand.qnt");
    const candManifest = path.join(dir, "cand.manifest.json");

    const r1 = spawnSync(
      process.execPath,
      [CLI_DIST, "emit", FOLIO_CORE, `--out=${plainOut}`, `--manifest=${plainManifest}`],
      { encoding: "utf8" },
    );
    assert.equal(r1.status, 0, r1.stderr);
    const m1 = JSON.parse(readFileSync(plainManifest, "utf8")) as { emitted: Record<string, unknown> };
    assert.equal("candidates" in m1.emitted, false);

    const r2 = spawnSync(
      process.execPath,
      [CLI_DIST, "emit", FOLIO_CORE, "--candidates=mergeCell", `--out=${candOut}`, `--manifest=${candManifest}`],
      { encoding: "utf8" },
    );
    assert.equal(r2.status, 0, r2.stderr);
    const m2 = JSON.parse(readFileSync(candManifest, "utf8")) as { emitted: Record<string, unknown> };
    assert.deepEqual(m2.emitted.candidates, ["mergeCell"]);
  });
});

// ── Accepted clause shapes, types, and binder hygiene ────────

test("candidates supports flipped ===/==, bigint, extra relational constraints, and parameter hygiene", (t) => {
  const src = `
export interface Item {
  flag: boolean;
  count: number;
  big: bigint;
  label: string;
}

export function pickBigger(x: number, y: number): boolean {
  //@ ensures \\result === (x >= y)
  return x >= y;
}

export function combine(a: Item, b: Item, _r: number, _b: string, _v: boolean): Item {
  //@ ensures (a.flag || b.flag) === \\result.flag
  //@ ensures \\result.count == (pickBigger(a.count, b.count) ? a.count : b.count)
  //@ ensures (pickBigger(a.count, b.count) ? a.big : b.big) == \\result.big
  //@ ensures \\result.label === (a.flag ? a.label : _b)
  //@ ensures \\result.count >= a.count && \\result.count >= b.count
  const takeA = pickBigger(a.count, b.count);
  return {
    flag: a.flag || b.flag,
    count: takeA ? a.count : b.count,
    big: takeA ? a.big : b.big,
    label: a.flag ? a.label : _b,
  };
}

export function makeItem(n: number, s: string): Item {
  //@ ensures \\result.flag === (n > 0) && \\result.count === n
  //@ ensures \\result.big === 0n
  //@ ensures \\result.label === s
  return { flag: n > 0, count: n, big: 0n, label: s };
}
`;
  const qnt = compileSource("items.ts", src, { candidates: ["combine", "makeItem"] });
  assert.match(qnt, /pure def combine_universe\(/);
  assert.match(qnt, /pure def combine_candidates\(/);
  assert.match(qnt, /pure def makeItem_universe\(/);
  assert.match(qnt, /pure def makeItem_candidates\(/);
  // Extra relational constraints stay in combine_ensures
  assert.match(qnt, /\(\(res\.count >= a\.count\)\)/);
  assert.match(qnt, /\(\(res\.count >= b\.count\)\)/);
  // Uses spread record update syntax and avoids colliding with _b / _v / _r parameters
  assert.match(qnt, /\{ \.\.\.__b, flag: __v \}/);
  assert.match(qnt, /\.filter\(__r => combine_ensures\(a, b, _r, _b, _v, __r\)\)/);
  // No default selector emitted for candidate functions
  assert.doesNotMatch(qnt, /pure def combine\(/);
  assert.doesNotMatch(qnt, /pure def makeItem\(/);

  quintTypecheck(qnt, "items.contracts.qnt", t);
});

// ── Strict fail-closed validation & negative cases ───────────

test("candidates fails clearly on unsupported requests, types, clauses, --include, and name collisions", () => {
  // 1. Unknown function name
  assert.throws(
    () =>
      compileSource(
        "u1.ts",
        `export interface R { x: number; }\nexport function f(a: R): R {\n  //@ ensures \\result.x === a.x\n  return a;\n}\n`,
        { candidates: ["missingFn"] },
      ),
    (err: unknown) =>
      err instanceof QuintEmitError &&
      err.diagnostics.some(d => d.section === "candidates" && d.message.includes("does not exist")),
  );

  // 2. Excluded by --include closure
  assert.throws(
    () =>
      compileSource(
        "u2.ts",
        `export interface R { x: number; }
export function keep(n: number): number {
  //@ ensures \\result === n + 1
  return n + 1;
}
export function other(a: R): R {
  //@ ensures \\result.x === a.x
  return a;
}
`,
        { include: ["keep"], candidates: ["other"] },
      ),
    (err: unknown) =>
      err instanceof QuintEmitError &&
      err.diagnostics.some(d => d.section === "candidates" && d.message.includes("excluded by --include")),
  );

  // 3. Non-record return type (bool)
  assert.throws(
    () =>
      compileSource(
        "u3.ts",
        `export function ok(x: number): boolean {\n  //@ ensures \\result === (x > 0)\n  return x > 0;\n}\n`,
        { candidates: ["ok"] },
      ),
    (err: unknown) =>
      err instanceof QuintEmitError &&
      err.diagnostics.some(d => d.section === "candidates" && d.message.includes("flat record")),
  );

  // 4. Named string-union field rejected
  assert.throws(
    () =>
      compileSource(
        "u4.ts",
        `export type Mode = "open" | "closed";
export interface R { mode: Mode; x: number; }
export function f(a: R): R {
  //@ ensures \\result.mode === a.mode
  //@ ensures \\result.x === a.x
  return a;
}
`,
        { candidates: ["f"] },
      ),
    (err: unknown) =>
      err instanceof QuintEmitError &&
      err.diagnostics.some(d => d.section === "candidates" && d.message.includes("R.mode")),
  );

  // 5. Inline string-union field rejected
  assert.throws(
    () =>
      compileSource(
        "u5.ts",
        `export interface R { mode: "open" | "closed"; x: number; }
export function f(a: R): R {
  //@ ensures \\result.mode === a.mode
  //@ ensures \\result.x === a.x
  return a;
}
`,
        { candidates: ["f"] },
      ),
    (err: unknown) =>
      err instanceof QuintEmitError &&
      err.diagnostics.some(d => d.section === "candidates" && d.message.includes("R.mode")),
  );

  // 6. Nested record / array field rejected
  assert.throws(
    () =>
      compileSource(
        "u6.ts",
        `export interface Inner { v: number; }
export interface Outer { inner: Inner; }
export function f(a: Outer): Outer {
  //@ ensures \\result.inner === a.inner
  return a;
}
`,
        { candidates: ["f"] },
      ),
    (err: unknown) =>
      err instanceof QuintEmitError &&
      err.diagnostics.some(d => d.section === "candidates" && d.message.includes("Outer.inner")),
  );

  // 7. Duplicate defining equality rejected
  assert.throws(
    () =>
      compileSource(
        "u7.ts",
        `export interface R { x: number; }
export function f(a: R, b: R): R {
  //@ ensures \\result.x === a.x
  //@ ensures \\result.x === b.x
  return a;
}
`,
        { candidates: ["f"] },
      ),
    (err: unknown) =>
      err instanceof QuintEmitError &&
      err.diagnostics.some(d => d.section === "candidates" && d.message.includes("duplicate")),
  );

  // 8. RHS referencing \result rejected
  assert.throws(
    () =>
      compileSource(
        "u8.ts",
        `export interface R { x: number; y: number; }
export function f(a: R): R {
  //@ ensures \\result.x === a.x
  //@ ensures \\result.y === \\result.x + 1
  return { x: a.x, y: a.x + 1 };
}
`,
        { candidates: ["f"] },
      ),
    (err: unknown) =>
      err instanceof QuintEmitError &&
      err.diagnostics.some(d => d.section === "candidates" && d.message.includes("\\result")),
  );

  // 9. Missing unconditional defining equality (only conditional implication)
  assert.throws(
    () =>
      compileSource(
        "u9.ts",
        `export interface R { x: number; y: number; }
export function f(a: R): R {
  //@ ensures \\result.x === a.x
  //@ ensures a.x > 0 ==> \\result.y === a.y
  return a;
}
`,
        { candidates: ["f"] },
      ),
    (err: unknown) =>
      err instanceof QuintEmitError &&
      err.diagnostics.some(d => d.section === "candidates" && d.message.includes("missing: y")),
  );

  // 10. Whole-record equality deferred / rejected
  assert.throws(
    () =>
      compileSource(
        "u10.ts",
        `export interface R { x: number; }
export function f(a: R): R {
  //@ ensures \\result === { x: a.x }
  return { x: a.x };
}
`,
        { candidates: ["f"] },
      ),
    (err: unknown) =>
      err instanceof QuintEmitError &&
      err.diagnostics.some(d => d.section === "candidates" && d.message.includes("Whole-record equality")),
  );

  // 11. Name collision with another emitted helper
  assert.throws(
    () =>
      compileSource(
        "u11.ts",
        `export interface R { x: number; }
export function foo(a: R): R {
  //@ ensures \\result.x === a.x
  return a;
}
export function foo_universe(n: number): number {
  //@ ensures \\result === n
  return n;
}
`,
        { candidates: ["foo"] },
      ),
    (err: unknown) =>
      err instanceof QuintEmitError &&
      err.diagnostics.some(d => d.section === "candidates" && d.message.includes("collides")),
  );

  // 12. Name collision with emitted type
  assert.throws(
    () =>
      compileSource(
        "u12.ts",
        `export interface R { x: number; }
export interface foo_candidates { z: number; }
export function foo(a: R): R {
  //@ ensures \\result.x === a.x
  return a;
}
`,
        { candidates: ["foo"] },
      ),
    (err: unknown) =>
      err instanceof QuintEmitError &&
      err.diagnostics.some(d => d.section === "candidates" && d.message.includes("collides")),
  );

  // 13. Missing local helper dependency referenced by defining equality
  assert.throws(
    () =>
      compileSource(
        "u13-dep.ts",
        `export interface R { x: number; }
export function unlowered(xs: number[]): number {
  //@ decreases xs.length
  if (xs.length === 0) return 0;
  return xs[0] + unlowered(xs.slice(2));
}
export function foo(xs: number[]): R {
  //@ ensures \\result.x === unlowered(xs)
  return { x: unlowered(xs) };
}
`,
        { candidates: ["foo"] },
      ),
    (err: unknown) =>
      err instanceof QuintEmitError &&
      err.diagnostics.some(d => d.section === "candidates" && d.message.includes("unlowered")),
  );

  // 14. CLI rejects empty --candidates= and removes stale output on error
  withTempTs(
    "u13.ts",
    `export function ok(x: number): boolean {\n  //@ ensures \\result === (x > 0)\n  return x > 0;\n}\n`,
    (srcPath, dir) => {
      const stale = path.join(dir, "u13.contracts.qnt");
      writeFileSync(stale, "// stale\n");

      const emptyFlag = spawnSync(process.execPath, [CLI_DIST, "emit", srcPath, "--candidates="], {
        encoding: "utf8",
      });
      assert.notEqual(emptyFlag.status, 0);
      assert.match(emptyFlag.stderr, /--candidates requires at least one function name/);

      const unsupported = spawnSync(process.execPath, [CLI_DIST, "emit", srcPath, "--candidates=ok"], {
        encoding: "utf8",
      });
      assert.notEqual(unsupported.status, 0);
      assert.equal(existsSync(stale), false, "stale output must be removed when --candidates fails");
    },
  );
});

// ── Freezing _universe across all 8 Folio mergeCell mutations ──

test("all 8 Folio mergeCell mutations preserve identical mergeCell_universe definitions", (t) => {
  if (!existsSync(FOLIO_CORE)) {
    t.skip("folio-lemmascript sibling checkout not present");
    return;
  }
  const typed = loadTypedInfo(FOLIO_CORE, { bodies: true });
  const baseline = emitQuintWithMetadata(typed, "core.ts", { candidates: ["mergeCell"] });
  assert.equal(baseline.diagnostics.length, 0);
  const baseUniverse = extractUniverseBlock(baseline.code, "mergeCell");

  const mergeIdx = typed.functions.findIndex(f => f.name === "mergeCell");
  assert.notEqual(mergeIdx, -1);
  const mergeFn = typed.functions[mergeIdx];
  assert.equal(mergeFn.ensures.length, 8, "expected 8 ensures clauses on Folio mergeCell");

  for (let i = 0; i < mergeFn.ensures.length; i++) {
    const mutated: TypedInfoOutput = {
      ...typed,
      functions: typed.functions.map((f, idx) =>
        idx === mergeIdx ? { ...f, ensures: f.ensures.filter((_, j) => j !== i) } : f,
      ),
    };
    const res = emitQuintWithMetadata(mutated, "core.ts", {
      candidates: ["mergeCell"],
      frozenUniverses: baseline.meta.candidateUniverses,
    });
    assert.equal(res.diagnostics.length, 0, `clause ${i} should emit without diagnostics`);
    const mutUniverse = extractUniverseBlock(res.code, "mergeCell");
    assert.equal(mutUniverse, baseUniverse, `mergeCell_universe must be identical when dropping clause ${i}`);
    quintTypecheck(res.code, `core_mut_${i}.contracts.qnt`, t);
  }
});

// ── Mutation dependency semantics (changed or missing helper) ─

test("mutateContracts reports emit-error when a candidate universe dependency disappears or changes definition", (t) => {
  if (!hasQuint()) {
    t.skip("quint CLI unavailable");
    return;
  }

  withTempDir("lsq-cand-dep-", (root) => {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const sourcePath = path.join(root, "src/pair.ts");
    const specPath = path.join(root, "specs/pair.qnt");

    writeFileSync(
      sourcePath,
      [
        "export interface Pair { x: number; y: number; }",
        "",
        "export function innerGate(a: number, b: number): boolean {",
        "  //@ ensures \\result === (a >= 0 && b >= 0)",
        "  return a >= 0 && b >= 0;",
        "}",
        "",
        "export function preferA(a: number, b: number): boolean {",
        "  //@ ensures \\result === (innerGate(a, b) && a >= b)",
        "  return innerGate(a, b) && a >= b;",
        "}",
        "",
        "export function soloBias(n: number): number {",
        "  //@ ensures \\result === n",
        "  return n;",
        "}",
        "",
        "export function boundedPick(n: number): number {",
        "  //@ requires 0 <= n && n <= 5",
        "  //@ ensures 0 <= \\result && \\result <= 5",
        "  //@ ensures \\result >= n",
        "  //@ ensures \\result <= n",
        "  return n;",
        "}",
        "",
        "export function unrelated(n: number): boolean {",
        "  //@ ensures \\result === (n > 0 && n < 10)",
        "  return n > 0 && n < 10;",
        "}",
        "",
        "export function mergePair(a: Pair, b: Pair): Pair {",
        "  //@ ensures \\result.x === (preferA(a.x, b.x) ? a.x : b.x)",
        "  //@ ensures \\result.y === soloBias(boundedPick(a.y))",
        "  return { x: preferA(a.x, b.x) ? a.x : b.x, y: soloBias(boundedPick(a.y)) };",
        "}",
        "",
      ].join("\n"),
    );

    writeFileSync(
      specPath,
      [
        "module pair {",
        '  import pair_contracts.* from "../src/pair.contracts"',
        "  var cur: Pair",
        "  var ok: bool",
        "  action init = all { cur' = { x: 3, y: 2 }, ok' = true }",
        "  action step = {",
        "    nondet picked = mergePair_candidates({ x: 1, y: 2 }, { x: 3, y: 4 }).oneOf()",
        "    nondet u = unrelated_valid(5).oneOf()",
        "    all { cur' = picked, ok' = u }",
        "  }",
        "  val Inv = cur.x == 3 and cur.y == 2 and ok",
        "}",
        "",
      ].join("\n"),
    );

    // 0. Disappearing direct dependency (`soloBias` sole clause dropped) -> emit-error
    const missingDepReport = mutateContracts({
      sourcePath,
      specPath,
      main: "pair",
      invariant: "Inv",
      candidates: ["mergePair"],
      functions: ["soloBias"],
      maxSamples: 20,
      maxSteps: 5,
      seed: "0x42",
    });
    assert.equal(missingDepReport.baselineOk, true, missingDepReport.baselineError);
    assert.equal(missingDepReport.summary.total, 1);
    assert.equal(missingDepReport.summary.emitError, 1);
    assert.ok(missingDepReport.results[0].detail?.includes("soloBias"));

    // 1. Direct dependency changed without disappearing (`preferA` conjunction split) -> emit-error
    const directReport = mutateContracts({
      sourcePath,
      specPath,
      main: "pair",
      invariant: "Inv",
      candidates: ["mergePair"],
      functions: ["preferA"],
      maxSamples: 20,
      maxSteps: 5,
      seed: "0x42",
    });
    assert.equal(directReport.baselineOk, true, directReport.baselineError);
    assert.equal(directReport.summary.total, 2);
    assert.equal(directReport.summary.emitError, 2);
    assert.ok(directReport.results.every(r => r.status === "emit-error" && r.detail?.includes("preferA")));

    // 2. Transitive dependency changed without disappearing (`innerGate` called by `preferA`) -> emit-error
    const transReport = mutateContracts({
      sourcePath,
      specPath,
      main: "pair",
      invariant: "Inv",
      candidates: ["mergePair"],
      functions: ["innerGate"],
      maxSamples: 20,
      maxSteps: 5,
      seed: "0x42",
    });
    assert.equal(transReport.baselineOk, true, transReport.baselineError);
    assert.equal(transReport.summary.total, 2);
    assert.equal(transReport.summary.emitError, 2);
    assert.ok(transReport.results.every(r => r.status === "emit-error" && r.detail?.includes("innerGate")));

    // 2b. Contract-backed int selector dependency mutated (`boundedPick` keeps selector def text, changes ensures) -> emit-error
    const selectorReport = mutateContracts({
      sourcePath,
      specPath,
      main: "pair",
      invariant: "Inv",
      candidates: ["mergePair"],
      functions: ["boundedPick"],
      maxSamples: 20,
      maxSteps: 5,
      seed: "0x42",
    });
    assert.equal(selectorReport.baselineOk, true, selectorReport.baselineError);
    assert.ok(selectorReport.summary.total >= 2);
    assert.equal(selectorReport.summary.emitError, selectorReport.summary.total);
    assert.ok(selectorReport.results.every(r => r.status === "emit-error" && r.detail?.includes("boundedPick")));

    // 3. Unrelated helper mutation still works normally (not blocked by mergePair_universe)
    const unrelatedReport = mutateContracts({
      sourcePath,
      specPath,
      main: "pair",
      invariant: "Inv",
      candidates: ["mergePair"],
      functions: ["unrelated"],
      maxSamples: 20,
      maxSteps: 5,
      seed: "0x42",
    });
    assert.equal(unrelatedReport.baselineOk, true, unrelatedReport.baselineError);
    assert.equal(unrelatedReport.summary.emitError, 0);

    // 4. Candidate function mutation with --include keeps helper in closure even when its only call site is dropped
    const scopedReport = mutateContracts({
      sourcePath,
      specPath,
      main: "pair",
      invariant: "Inv",
      include: ["mergePair", "unrelated"],
      candidates: ["mergePair"],
      functions: ["mergePair"],
      maxSamples: 30,
      maxSteps: 5,
      seed: "0x42",
    });
    assert.equal(scopedReport.baselineOk, true, scopedReport.baselineError);
    assert.equal(scopedReport.summary.total, 2);
    assert.equal(scopedReport.summary.emitError, 0);
    assert.equal(scopedReport.summary.killed, 2);

    // 5. CLI check --candidates and mutate --candidates work end-to-end
    const checkRun = spawnSync(
      process.execPath,
      [CLI_DIST, "check", sourcePath, "--candidates=mergePair"],
      { encoding: "utf8" },
    );
    assert.equal(checkRun.status, 0, checkRun.stderr);
    const cliMutOut = execFileSync(
      process.execPath,
      [
        CLI_DIST,
        "mutate",
        sourcePath,
        `--spec=${specPath}`,
        "--main=pair",
        "--invariant=Inv",
        "--candidates=mergePair",
        "--fn=mergePair",
        "--max-samples=30",
        "--max-steps=5",
        "--seed=0x42",
      ],
      { encoding: "utf8" },
    );
    assert.match(cliMutOut, /\[killed\s+\]\s+mergePair\[0\]/);
    assert.match(cliMutOut, /\[killed\s+\]\s+mergePair\[1\]/);
  });
});

// ── Folio deterministic Tea/Coffee collision acceptance test ─

test("Folio acceptance test: deterministic Tea/Coffee collision exposes dropped textActor postcondition", (t) => {
  if (!hasQuint() || !existsSync(FOLIO_CORE) || !existsSync(FOLIO_SPEC)) {
    t.skip("quint CLI or folio-lemmascript sibling checkout unavailable");
    return;
  }

  withTempDir("lsq-folio-accept-", (root) => {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));

    const typed = loadTypedInfo(FOLIO_CORE, { bodies: true });
    const baseline = emitQuintWithMetadata(typed, "core.ts", { candidates: ["mergeCell"] });
    assert.equal(baseline.diagnostics.length, 0);

    const mergeIdx = typed.functions.findIndex(f => f.name === "mergeCell");
    const textActorIdx = 4; // \result.textActor === ...
    assert.ok(mergeIdx >= 0);

    const mutatedTyped: TypedInfoOutput = {
      ...typed,
      functions: typed.functions.map((f, idx) =>
        idx === mergeIdx ? { ...f, ensures: f.ensures.filter((_, j) => j !== textActorIdx) } : f,
      ),
    };
    const mutated = emitQuintWithMetadata(mutatedTyped, "core.ts", {
      candidates: ["mergeCell"],
      frozenUniverses: baseline.meta.candidateUniverses,
    });
    assert.equal(mutated.diagnostics.length, 0);
    assert.equal(
      extractUniverseBlock(mutated.code, "mergeCell"),
      extractUniverseBlock(baseline.code, "mergeCell"),
      "dropped textActor mutation must keep mergeCell_universe identical",
    );

    const folioSpecOriginal = readFileSync(FOLIO_SPEC, "utf8");
    const handwrittenBlockMatch = folioSpecOriginal.match(
      /pure def candidates\(a: Cell, b: Cell\): Set\[Cell\] = \{[\s\S]*?\n  \}/,
    );
    assert.ok(handwrittenBlockMatch, "expected handwritten candidates in folio.qnt");
    const handwrittenDef = handwrittenBlockMatch[0].replace(
      "pure def candidates(",
      "pure def handwritten_candidates(",
    );

    // Replace Folio's handwritten candidates with generated mergeCell_candidates and append
    // deterministic Tea/Coffee runs exercising both models against original & mutated contracts.
    const folioBodyWithoutClosing = folioSpecOriginal
      .replace(
        /pure def candidates\(a: Cell, b: Cell\): Set\[Cell\] = \{[\s\S]*?\n  \}/,
        `pure def candidates(a: Cell, b: Cell): Set[Cell] =\n    mergeCell_candidates(a, b)\n\n  ${handwrittenDef}`,
      )
      .replace(/\}\s*$/, "");

    const deterministicHarness = `
  pure val serverCell0: Cell = initialCell("a")
  pure val teaCell0: Cell = changeText(serverCell0, "Tea", 2, 1)
  pure val coffeeCell0: Cell = changeText(serverCell0, "Coffee", 2, 2)
  pure val collidingTea0: Cell = { ...teaCell0, textActor: 2 }

  action stepTeaByActor1 = {
    val old = state.replicas[0]
    val cell = changeText(old.cells[0], "Tea", 2, 1)
    val updated = old.cells.replaceAt(0, cell)
    state' = { ...state, replicas: state.replicas.replaceAt(0, { ...old, cells: updated, durable: updated, clock: 2 }) }
  }

  action stepCoffeeByActor2 = {
    val old = state.replicas[1]
    val cell = changeText(old.cells[0], "Coffee", 2, 2)
    val updated = old.cells.replaceAt(0, cell)
    state' = { ...state, replicas: state.replicas.replaceAt(1, { ...old, cells: updated, durable: updated, clock: 2 }) }
  }

  action stepDeliverGeneratedCollision = {
    val teaCells = state.replicas[0].cells
    val cands = mergeCell_candidates(state.server[0], teaCells[0])
    all {
      collidingTea0.in(cands),
      state' = { ...state, server: [collidingTea0, state.server[1]] }
    }
  }

  run originalContractTest = init
    .then(stepTeaByActor1)
    .then(stepCoffeeByActor2)
    .expect(
      teaCell0.in(handwritten_candidates(serverCell0, teaCell0)) and
      not(collidingTea0.in(handwritten_candidates(serverCell0, teaCell0))) and
      teaCell0.in(mergeCell_candidates(serverCell0, teaCell0)) and
      not(collidingTea0.in(mergeCell_candidates(serverCell0, teaCell0))) and
      Safety
    )

  run droppedTextActorHandwrittenMissesTest = init
    .then(stepTeaByActor1)
    .then(stepCoffeeByActor2)
    .expect(
      teaCell0.in(handwritten_candidates(serverCell0, teaCell0)) and
      not(collidingTea0.in(handwritten_candidates(serverCell0, teaCell0))) and
      handwritten_candidates(serverCell0, teaCell0).forall(c => compatible(c, coffeeCell0))
    )

  run droppedTextActorGeneratedKillsSafetyTest = init
    .then(stepTeaByActor1)
    .then(stepCoffeeByActor2)
    .expect(
      teaCell0.in(mergeCell_candidates(serverCell0, teaCell0)) and
      collidingTea0.in(mergeCell_candidates(serverCell0, teaCell0))
    )
    .then(stepDeliverGeneratedCollision)
    .expect(not(compatible(state.server[0], state.replicas[1].durable[0])) and not(Safety))
}
`;

    const specOut = path.join(root, "specs/folio.qnt");
    const contractsOut = path.join(root, "src/core.contracts.qnt");
    writeFileSync(specOut, folioBodyWithoutClosing + deterministicHarness);

    // Phase A: Original contract -> both handwritten and generated exclude collidingTea0 and keep teaCell0
    writeFileSync(contractsOut, baseline.code);
    execFileSync("quint", ["typecheck", specOut], { stdio: "pipe" });
    execFileSync(
      "quint",
      ["test", specOut, "--main=folio", "--backend=typescript", "--match=originalContractTest", "--max-samples=1"],
      { stdio: "pipe" },
    );

    // Phase B: Dropped textActor postcondition -> handwritten misses collision; generated catches it and fails Safety
    writeFileSync(contractsOut, mutated.code);
    execFileSync("quint", ["typecheck", specOut], { stdio: "pipe" });
    execFileSync(
      "quint",
      [
        "test",
        specOut,
        "--main=folio",
        "--backend=typescript",
        "--match=droppedTextActor",
        "--max-samples=1",
      ],
      { stdio: "pipe" },
    );
  });
});

// ── End-to-end Folio mutate --candidates=mergeCell ───────────

test("mutateContracts with --candidates=mergeCell runs cleanly on Folio spec without handwritten builder", (t) => {
  if (!hasQuint() || !existsSync(FOLIO_CORE) || !existsSync(FOLIO_SPEC)) {
    t.skip("quint CLI or folio-lemmascript sibling checkout unavailable");
    return;
  }

  withTempDir("lsq-folio-mut-", (root) => {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const coreCopy = path.join(root, "src/core.ts");
    const specCopy = path.join(root, "specs/folio.qnt");
    writeFileSync(coreCopy, readFileSync(FOLIO_CORE, "utf8"));
    const simplifiedSpec = readFileSync(FOLIO_SPEC, "utf8").replace(
      /pure def candidates\(a: Cell, b: Cell\): Set\[Cell\] = \{[\s\S]*?\n  \}/,
      "pure def candidates(a: Cell, b: Cell): Set[Cell] =\n    mergeCell_candidates(a, b)",
    );
    writeFileSync(specCopy, simplifiedSpec);

    const report = mutateContracts({
      sourcePath: coreCopy,
      specPath: specCopy,
      invariant: "Safety",
      candidates: ["mergeCell"],
      functions: ["mergeCell"],
      maxSamples: 30,
      maxSteps: 15,
      seed: "0xf0110",
    });

    assert.equal(report.baselineOk, true, report.baselineError);
    assert.equal(report.summary.total, 8);
    assert.equal(report.summary.emitError, 0);
    assert.equal(report.summary.typecheckError, 0);
    assert.equal(report.summary.runtimeError, 0);
    const delClause = report.results.find(r => r.clausePreview.includes("res.deleted"));
    assert.equal(delClause?.status, "killed");
  });
});
