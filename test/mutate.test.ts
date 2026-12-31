import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { isQuintViolationOutput, mutateContracts } from "../src/mutate.js";

function hasQuint(): boolean {
  try {
    execFileSync("quint", ["--version"], { stdio: "ignore" });
    return true;
  } catch {
    return false;
  }
}

test("mutateContracts kills missing completeness clause in Quintet findContiguous", (t) => {
  const sourcePath = path.resolve("../quintet-lemmascript/src/allocator.ts");
  const specPath = path.resolve("../quintet-lemmascript/specs/quintet.qnt");
  if (!hasQuint() || !existsSync(sourcePath) || !existsSync(specPath)) {
    t.skip("quint CLI or quintet-lemmascript sibling checkout unavailable");
    return;
  }

  const report = mutateContracts({
    sourcePath,
    specPath,
    main: "quintet",
    invariant: "SafetyInv",
    functions: ["findContiguous"],
    maxSamples: 100,
    maxSteps: 25,
    seed: "0x42",
  });

  assert.equal(report.baselineOk, true, report.baselineError);
  assert.ok(report.summary.total >= 4);
  assert.ok(report.summary.killed >= 1, `expected at least 1 killed clause, got ${JSON.stringify(report.results)}`);
  // Specifically, dropping completeness must be killed by NoWastedCapacityInv
  const completeness = report.results.find(r => r.clausePreview.includes("k > 0") && r.clausePreview.includes("(-1)"));
  assert.ok(completeness, "expected completeness clause in report");
  assert.equal(completeness.status, "killed");
});

test("mutateContracts kills missing deletion clause in Folio mergeCell", (t) => {
  const sourcePath = path.resolve("../folio-lemmascript/src/core.ts");
  const specPath = path.resolve("../folio-lemmascript/specs/folio.qnt");
  if (!hasQuint() || !existsSync(sourcePath) || !existsSync(specPath)) {
    t.skip("quint CLI or folio-lemmascript sibling checkout unavailable");
    return;
  }

  const usesGeneratedCandidates = readFileSync(specPath, "utf8").includes("mergeCell_candidates");
  const report = mutateContracts({
    sourcePath,
    specPath,
    invariant: "Safety",
    ...(usesGeneratedCandidates ? { candidates: ["mergeCell"] } : {}),
    functions: ["mergeCell"],
    maxSamples: 80,
    maxSteps: 20,
    seed: "0xf0110",
  });

  assert.equal(report.baselineOk, true, report.baselineError);
  const delClause = report.results.find(r => r.clausePreview.includes("res.deleted"));
  assert.ok(delClause, "expected res.deleted clause in report");
  assert.equal(delClause.status, "killed");
  assert.ok(delClause.counterexampleSteps && delClause.counterexampleSteps > 0);
});

test("mutateContracts splits definitional boolean conjunctions into sub-conjuncts (Baton canAcceptToken)", (t) => {
  const sourcePath = path.resolve("../baton-lemmascript/src/queue.ts");
  const specPath = path.resolve("../baton-lemmascript/specs/baton.qnt");
  if (!hasQuint() || !existsSync(sourcePath) || !existsSync(specPath)) {
    t.skip("quint CLI or baton-lemmascript sibling checkout unavailable");
    return;
  }

  const report = mutateContracts({
    sourcePath,
    specPath,
    main: "baton",
    invariant: "SafetyInv",
    functions: ["canAcceptToken"],
    maxSamples: 150,
    maxSteps: 25,
    seed: "0x42",
  });

  assert.equal(report.baselineOk, true, report.baselineError);
  assert.equal(report.summary.emitError, 0, `expected zero emit-errors on sub-conjunct mutation: ${JSON.stringify(report.results)}`);
  assert.equal(report.results.length, 4, `expected 4 sub-conjuncts for canAcceptToken, got ${report.results.length}`);
  assert.ok(
    report.results.every(r => r.subClauseIndex !== undefined && r.clauseLabel?.startsWith("canAcceptToken[0.")),
    "expected sub-conjunct indices and labels",
  );
  const deadlineConjunct = report.results.find(r => r.clausePreview.includes("leaseUntil"));
  assert.ok(deadlineConjunct, `expected leaseUntil conjunct in report: ${JSON.stringify(report.results)}`);
  assert.equal(deadlineConjunct.status, "killed");
  assert.ok(deadlineConjunct.counterexampleSteps && deadlineConjunct.counterexampleSteps > 0);
});

test("mutateContracts classifies Quint runtime errors as runtime-error (not typecheck-error) and CLI prints reason", (t) => {
  if (!hasQuint()) {
    t.skip("quint CLI unavailable");
    return;
  }

  const root = mkdtempSync(path.join(tmpdir(), "lsq-mutate-runtime-"));
  try {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    // The word "violation" in a diagnostic path must not count as an invariant failure.
    const sourcePath = path.join(root, "src/violation.ts");
    const specPath = path.join(root, "specs/singleton.qnt");

    writeFileSync(
      sourcePath,
      [
        "export function wrap(xs: number[]): number {",
        "  //@ ensures xs.length > 0",
        "  //@ ensures xs[0] === \\result",
        "  return xs[0];",
        "}",
        "",
      ].join("\n"),
    );

    writeFileSync(
      specPath,
      [
        "module singleton {",
        '  import violation_contracts.* from "../src/violation.contracts"',
        "  var x: int",
        "  action init = { x' = 1 }",
        "  action step = {",
        "    val emptyOk = wrap_ensures([], 1)",
        "    val cands = Set(1, 2).filter(r => wrap_ensures([1], r))",
        "    nondet picked = cands.oneOf()",
        "    x' = if (emptyOk) 0 else picked",
        "  }",
        "  val Inv = x == 1",
        "}",
        "",
      ].join("\n"),
    );

    const report = mutateContracts({
      sourcePath,
      specPath,
      main: "singleton",
      invariant: "Inv",
      maxSamples: 20,
      maxSteps: 5,
      seed: "0x42",
    });

    assert.equal(report.baselineOk, true, report.baselineError);
    assert.equal(report.summary.total, 2);
    assert.equal(report.summary.typecheckError, 0);
    assert.equal(report.summary.runtimeError, 1);
    assert.equal(report.summary.killed, 1);

    const lenClause = report.results.find(r => r.clauseIndex === 0);
    const elemClause = report.results.find(r => r.clauseIndex === 1);
    assert.equal(lenClause?.status, "runtime-error");
    assert.ok(lenClause?.detail && lenClause.detail.length > 0, "expected runtime error detail");
    assert.equal(elemClause?.status, "killed");

    // Verify CLI output shows [runtime-error  ] with a concise reason and summary count
    const cliOut = execFileSync(
      process.execPath,
      [
        path.resolve("dist/cli.js"),
        "mutate",
        sourcePath,
        `--spec=${specPath}`,
        "--main=singleton",
        "--invariant=Inv",
        "--max-samples=20",
        "--max-steps=5",
        "--seed=0x42",
      ],
      { encoding: "utf8" },
    );
    assert.match(cliOut, /\[runtime-error\s+\]\s+wrap\[0\].*—\s+\S+/);
    assert.match(cliOut, /1 runtime-error/);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("mutateContracts copies sibling .contracts.qnt files for multi-module specs", (t) => {
  if (!hasQuint()) {
    t.skip("quint CLI unavailable");
    return;
  }

  const root = mkdtempSync(path.join(tmpdir(), "lsq-mutate-sibling-"));
  try {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const aPath = path.join(root, "src/a.ts");
    const bContractsPath = path.join(root, "src/b.contracts.qnt");
    const specPath = path.join(root, "specs/combined.qnt");

    writeFileSync(
      aPath,
      [
        "export function clamp(x: number): number {",
        "  //@ ensures \\result === 0 || \\result === 1",
        "  //@ ensures x > 0 ==> \\result === 1",
        "  return x > 0 ? 1 : 0;",
        "}",
        "",
      ].join("\n"),
    );

    writeFileSync(
      bContractsPath,
      [
        "module b_contracts {",
        "  pure def helper(v: int): int = v + 1",
        "}",
        "",
      ].join("\n"),
    );

    writeFileSync(
      specPath,
      [
        "module combined {",
        '  import a_contracts.* from "../src/a.contracts"',
        '  import b_contracts.* from "../src/b.contracts"',
        "  var out: int",
        "  action init = { out' = helper(1) }",
        "  action step = {",
        "    nondet c = clamp_valid(5).oneOf()",
        "    out' = helper(c)",
        "  }",
        "  val PosInv = out == 2",
        "}",
        "",
      ].join("\n"),
    );

    const report = mutateContracts({
      sourcePath: aPath,
      specPath,
      main: "combined",
      invariant: "PosInv",
      maxSamples: 30,
      maxSteps: 5,
      seed: "0x42",
    });

    assert.equal(report.baselineOk, true, report.baselineError);
    const posClause = report.results.find(r => r.clauseIndex === 1);
    assert.equal(posClause?.status, "killed");
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("mutateContracts supports --include to scope emission and mutation to selected functions", (t) => {
  if (!hasQuint()) {
    t.skip("quint CLI unavailable");
    return;
  }

  const root = mkdtempSync(path.join(tmpdir(), "lsq-mutate-include-"));
  try {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const sourcePath = path.join(root, "src/mixed.ts");
    const specPath = path.join(root, "specs/mixed.qnt");

    // Contains an un-lowerable imperative pure helper referenced by `legacy` alongside `clamp`
    writeFileSync(
      sourcePath,
      [
        "//@ pure",
        "export function sumLoop(xs: number[]): number {",
        "  //@ ensures \\result >= 0",
        "  let s = 0;",
        "  for (let i = 0; i < xs.length; i++) {",
        "    //@ invariant 0 <= i && i <= xs.length",
        "    //@ invariant s >= 0",
        "    if (xs[i] > 0) s += xs[i];",
        "  }",
        "  return s;",
        "}",
        "",
        "export function legacy(xs: number[]): boolean {",
        "  //@ ensures \\result ==> sumLoop(xs) >= 0",
        "  return sumLoop(xs) >= 0;",
        "}",
        "",
        "export function clamp(x: number): number {",
        "  //@ ensures \\result === 0 || \\result === 1",
        "  //@ ensures x > 0 ==> \\result === 1",
        "  return x > 0 ? 1 : 0;",
        "}",
        "",
      ].join("\n"),
    );

    writeFileSync(
      specPath,
      [
        "module mixed {",
        '  import mixed_contracts.* from "../src/mixed.contracts"',
        "  var out: int",
        "  action init = { out' = 1 }",
        "  action step = {",
        "    nondet c = clamp_valid(5).oneOf()",
        "    out' = c",
        "  }",
        "  val Inv = out == 1",
        "}",
        "",
      ].join("\n"),
    );

    const report = mutateContracts({
      sourcePath,
      specPath,
      main: "mixed",
      invariant: "Inv",
      include: ["clamp"],
      maxSamples: 30,
      maxSteps: 5,
      seed: "0x42",
    });

    assert.equal(report.baselineOk, true, report.baselineError);
    assert.equal(report.summary.total, 2);
    assert.ok(report.results.every(r => r.fn === "clamp"));
    assert.equal(report.results.find(r => r.clauseIndex === 1)?.status, "killed");

    // Also verify the CLI accepts --include=clamp
    const cliOut = execFileSync(
      process.execPath,
      [
        path.resolve("dist/cli.js"),
        "mutate",
        sourcePath,
        `--spec=${specPath}`,
        "--main=mixed",
        "--invariant=Inv",
        "--include=clamp",
        "--max-samples=30",
        "--max-steps=5",
        "--seed=0x42",
      ],
      { encoding: "utf8" },
    );
    assert.match(cliOut, /\[killed\s+\]\s+clamp\[1\]/);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("mutateContracts extracts clause previews and kills missing clauses on parameterized contracts", (t) => {
  if (!hasQuint()) {
    t.skip("quint CLI unavailable");
    return;
  }

  const root = mkdtempSync(path.join(tmpdir(), "lsq-mutate-param-"));
  try {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const sourcePath = path.join(root, "src/alloc.ts");
    const specPath = path.join(root, "specs/alloc.qnt");

    writeFileSync(
      sourcePath,
      [
        "//@ pure",
        "export function findZero(xs: number[]): number {",
        "  //@ ensures \\result === -1 || (0 <= \\result && \\result < xs.length)",
        "  //@ ensures \\result >= 0 ==> xs[\\result] === 0",
        "  //@ ensures \\result === -1 ==> forall(i, 0 <= i && i < xs.length ==> xs[i] !== 0)",
        "  for (let i = 0; i < xs.length; i++) {",
        "    if (xs[i] === 0) return i;",
        "  }",
        "  return -1;",
        "}",
        "",
        "export function hasZero(xs: number[]): boolean {",
        "  //@ ensures \\result === (findZero(xs) >= 0)",
        "  return findZero(xs) >= 0;",
        "}",
        "",
      ].join("\n"),
    );

    writeFileSync(
      specPath,
      [
        "module alloc {",
        '  import alloc_contracts.* from "../src/alloc.contracts"',
        "  pure def leftmostZero(xs: List[int]): int =",
        "    range(0, xs.length()).foldl(-1, (first, i) => if (first < 0 and xs[i] == 0) i else first)",
        "  var xs: List[int]",
        "  var chosen: int",
        "  var ok: bool",
        "  action init = all { xs' = [1, 0, 1], chosen' = 1, ok' = true }",
        "  action step = {",
        "    nondet idx = findZero_valid(xs).oneOf()",
        "    all {",
        "      xs' = xs,",
        "      chosen' = idx,",
        "      ok' = hasZero_ensures(leftmostZero, xs, true) and (idx >= 0 implies xs[idx] == 0),",
        "    }",
        "  }",
        "  val Inv = ok and (chosen >= 0 or xs.indices().forall(i => xs[i] != 0))",
        "}",
        "",
      ].join("\n"),
    );

    const report = mutateContracts({
      sourcePath,
      specPath,
      main: "alloc",
      invariant: "Inv",
      functions: ["findZero", "hasZero"],
      maxSamples: 50,
      maxSteps: 10,
      seed: "0x42",
    });

    assert.equal(report.baselineOk, true, report.baselineError);
    const hasZeroRes = report.results.find(r => r.fn === "hasZero");
    assert.ok(hasZeroRes, "expected hasZero mutation entry");
    assert.match(hasZeroRes.clausePreview, /model_findZero/, "expected real Quint clause preview despite function-typed param parens");
    const completeness = report.results.find(r => r.fn === "findZero" && r.clauseIndex === 2);
    assert.equal(completeness?.status, "killed");
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("isQuintViolationOutput distinguishes anchored violations from runtime errors and filenames", () => {
  assert.equal(
    isQuintViolationOutput(
      "\x1b[31m[violation]\x1b[39m Found an issue (4ms at 250 traces/second).\n",
      "error: Invariant violated\n",
    ),
    true,
  );
  assert.equal(
    isQuintViolationOutput(
      "\n[violation] Found an issue (120ms).\n",
      "error: Invariant Safety is violated.\n",
    ),
    true,
  );
  assert.equal(
    isQuintViolationOutput(
      "[error] Runtime error (2ms at 500 traces/second).\n",
      "Error [QNT510]: Out of bounds, nth(0)\n  at /tmp/src/violation.contracts.qnt:8:29\nerror: Runtime error\n",
    ),
    false,
  );
  assert.equal(
    isQuintViolationOutput(
      "[failure] TLC encountered an error (50ms).\n",
      "error: evaluation failed in violation.qnt\n",
    ),
    false,
  );
});
