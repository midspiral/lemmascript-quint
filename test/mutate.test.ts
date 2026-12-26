import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { mutateContracts } from "../src/mutate.js";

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
  assert.equal(completeness.witness, "minimum");
  assert.ok(completeness.counterexampleSteps && completeness.counterexampleSteps > 0);
});

test("mutateContracts kills missing deletion clause in Folio mergeCell", (t) => {
  const sourcePath = path.resolve("../folio-lemmascript/src/core.ts");
  const specPath = path.resolve("../folio-lemmascript/specs/folio.qnt");
  if (!hasQuint() || !existsSync(sourcePath) || !existsSync(specPath)) {
    t.skip("quint CLI or folio-lemmascript sibling checkout unavailable");
    return;
  }

  const report = mutateContracts({
    sourcePath,
    specPath,
    invariant: "Safety",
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
    const sourcePath = path.join(root, "src/singleton.ts");
    const specPath = path.join(root, "specs/singleton.qnt");

    writeFileSync(
      sourcePath,
      [
        "export function wrap(x: number): number[] {",
        "  //@ ensures \\result.length === 1",
        "  //@ ensures \\result[0] === x",
        "  return [x];",
        "}",
        "",
      ].join("\n"),
    );

    writeFileSync(
      specPath,
      [
        "module singleton {",
        '  import singleton_contracts.* from "../src/singleton.contracts"',
        "  var xs: List[int]",
        "  action init = { xs' = [1] }",
        "  action step = {",
        "    val cands = Set([], [1], [2]).filter(r => wrap_ensures(1, r))",
        "    nondet picked = cands.oneOf()",
        "    xs' = picked",
        "  }",
        "  val Inv = xs == [1]",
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

test("simulation probes lost uniqueness without certifying a surviving scalar", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "lsq-selector-mutation-"));
  try {
    const sourcePath = path.join(dir, "sample.ts");
    const specPath = path.join(dir, "probe.qnt");
    writeFileSync(sourcePath, String.raw`
export function bounded(n: number): number {
  //@ ensures 0 <= \result && \result <= 2
  //@ ensures \result <= 0
  //@ ensures \result >= 0
  return 0;
}
`);
    writeFileSync(specPath, `
module probe {
  import sample_contracts.* from "./sample.contracts"
  var value: int
  action init = value' = 0
  action step = value' = bounded(1)
  val safe = value == 0
}
`);
    const report = mutateContracts({ sourcePath, specPath, invariant: "safe", maxSteps: 1, maxSamples: 1 });
    assert.equal(report.baselineOk, true, report.baselineError);
    const weakened = report.results.find(r => r.clausePreview.includes("res <= 0"));
    assert.equal(weakened?.status, "killed", JSON.stringify(report.results));
    assert.equal(weakened.witness, "maximum");
    assert.ok(weakened.counterexampleSteps);
    assert.equal(report.results.find(r => r.clausePreview === "((res >= 0))")?.status, "survived");

    writeFileSync(specPath, `
module probe {
  import sample_contracts.* from "./sample.contracts"
  var value: int
  action init = value' = 0
  action step = { nondet x = bounded_valid(1).oneOf() value' = x }
  val safe = value >= 0
}
`);
    const oracleOnly = mutateContracts({ sourcePath, specPath, invariant: "safe", maxSteps: 1, maxSamples: 1 });
    const relational = oracleOnly.results.find(r => r.clausePreview.includes("res <= 0"));
    assert.equal(relational?.status, "survived", JSON.stringify(oracleOnly));
    assert.equal(relational.witness, undefined);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
