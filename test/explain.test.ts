import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { loadTypedInfo, mutateContracts, type MutationReport } from "../src/index.js";
import { createMutationSandbox, explainSurvivingMutation, parseExplainProbeOutput } from "../src/mutate.js";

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

// Self-contained Runoff-shaped ballot admission contract & protocol fixture
// so CI always exercises the 3-stage acceptance test without external checkouts.
const RUNOFF_TALLY_FIXTURE = `
export type PollStatus = "open" | "closed";
export type AuthMode = "open" | "email";

export interface Ballot {
  voterId: string;
  ranking: string[];
}

export function canAcceptBallot(
  status: PollStatus,
  authMode: AuthMode,
  voterId: string,
  verifiedEmail: string,
  ranking: string[],
  validCandidates: ReadonlySet<string>,
): boolean {
  //@ ensures \\result === (status === "open" && voterId !== "" && (authMode === "open" || (verifiedEmail !== "" && voterId === verifiedEmail)) && ranking.length > 0 && forall(i, 0 <= i && i < ranking.length ==> validCandidates.has(ranking[i])))
  if (status !== "open" || voterId === "" || ranking.length === 0) return false;
  if (authMode === "email" && (verifiedEmail === "" || voterId !== verifiedEmail)) return false;
  for (let i = 0; i < ranking.length; i++) {
    //@ invariant 0 <= i && i <= ranking.length
    //@ invariant forall(j, 0 <= j && j < i ==> validCandidates.has(ranking[j]))
    if (!validCandidates.has(ranking[i])) return false;
  }
  return true;
}
`;

function buildRunoffSpec(opts: { widerInputs: boolean; nonemptyRankingsInv: boolean }): string {
  const voterDomain = opts.widerInputs ? 'VOTERS.union(Set(""))' : "VOTERS";
  const rankingDomain = opts.widerInputs ? 'RANKINGS.union(Set([], ["unknown"]))' : "RANKINGS";
  const extraInvDecl = opts.nonemptyRankingsInv
    ? "  val NonemptyRankingsInv =\n    ballots.indices().forall(i => ballots[i].ranking.length() > 0)\n"
    : "";
  const extraInvConj = opts.nonemptyRankingsInv ? "NonemptyRankingsInv and\n    " : "";

  return `module runoff {
  import tally_contracts.* from "../src/tally.contracts"

  pure val CANDIDATE_SET: Set[str] = Set("A", "B", "C")
  pure val VOTERS: Set[str] = Set("v1", "v2", "v3")
  pure val AUTH_MODES: Set[AuthMode] = Set("open", "email")
  pure val RANKINGS: Set[List[str]] = Set(["A"], ["B"], ["C"], ["A", "B"])

  var authMode: AuthMode
  var verifiedVoters: Set[str]
  var status: PollStatus
  var ballots: List[Ballot]
  var closedVoteAccepted: bool
  var impersonationOccurred: bool

  action init = {
    nondet mode = AUTH_MODES.oneOf()
    all {
      authMode' = mode,
      verifiedVoters' = Set(),
      status' = "open",
      ballots' = [],
      closedVoteAccepted' = false,
      impersonationOccurred' = false,
    }
  }

  action verifyVoter(voter: str): bool = all {
    authMode == "email",
    not(voter.in(verifiedVoters)),
    authMode' = authMode,
    verifiedVoters' = verifiedVoters.union(Set(voter)),
    status' = status,
    ballots' = ballots,
    closedVoteAccepted' = closedVoteAccepted,
    impersonationOccurred' = impersonationOccurred,
  }

  action closePoll: bool = all {
    status == "open",
    authMode' = authMode,
    verifiedVoters' = verifiedVoters,
    status' = "closed",
    ballots' = ballots,
    closedVoteAccepted' = closedVoteAccepted,
    impersonationOccurred' = impersonationOccurred,
  }

  action submitVote(voter: str, verifiedEmail: str, ranking: List[str]): bool = {
    val acceptSet = canAcceptBallot_valid(status, authMode, voter, verifiedEmail, ranking, CANDIDATE_SET)
    all {
      acceptSet.size() > 0,
      nondet accepted = acceptSet.oneOf()
      if (accepted) {
        val entry: Ballot = { voterId: voter, ranking: ranking }
        val badAuth = authMode == "email" and (verifiedEmail == "" or verifiedEmail != voter)
        all {
          authMode' = authMode,
          verifiedVoters' = verifiedVoters,
          status' = status,
          ballots' = ballots.append(entry),
          closedVoteAccepted' = (closedVoteAccepted or status == "closed"),
          impersonationOccurred' = (impersonationOccurred or badAuth),
        }
      } else all {
        authMode' = authMode,
        verifiedVoters' = verifiedVoters,
        status' = status,
        ballots' = ballots,
        closedVoteAccepted' = closedVoteAccepted,
        impersonationOccurred' = impersonationOccurred,
      }
    }
  }

  action step = any {
    { nondet v = VOTERS.oneOf(); verifyVoter(v) },
    {
      nondet v = ${voterDomain}.oneOf()
      nondet ve = verifiedVoters.union(Set("")).oneOf()
      nondet r = ${rankingDomain}.oneOf()
      submitVote(v, ve, r)
    },
    closePoll,
  }

  val ValidVotersInv = ballots.indices().forall(i => ballots[i].voterId != "")
  val ValidCandidatesInv = ballots.indices().forall(i =>
    ballots[i].ranking.indices().forall(j => ballots[i].ranking[j].in(CANDIDATE_SET)))
  val ClosedNoVoteInv = not(closedVoteAccepted)
  val NoImpersonationInv = not(impersonationOccurred)
${extraInvDecl}
  val RunoffSafety =
    ${extraInvConj}ValidVotersInv and
    ValidCandidatesInv and
    ClosedNoVoteInv and
    NoImpersonationInv
}
`;
}

// ── Unit tests for probe output parser ───────────────────────

test("parseExplainProbeOutput handles single-line, multi-line, 0/1/N-arg, unrelated debug lines, and error cases", () => {
  const tok = "deadbeef";

  // 1. Multi-arg with unrelated preceding user q::debug output
  const multi = [
    "> USER_DEBUG some other stuff",
    `> __LSQ_ORIG_${tok}__ Set(false)`,
    `> __LSQ_MUT_${tok}__ Set(true)`,
    `> __LSQ_ARGS_${tok}__ ("open", "open", "v1", "", [], Set("A", "B", "C"))`,
    `> __LSQ_END_${tok}__ true`,
  ].join("\n");
  const rMulti = parseExplainProbeOutput(multi, tok, 6);
  assert.equal(rMulti.kind, "difference");
  assert.equal(rMulti.witness.args, '("open", "open", "v1", "", [], Set("A", "B", "C"))');
  assert.deepEqual(rMulti.witness.originalAnswers, [false]);
  assert.deepEqual(rMulti.witness.mutatedAnswers, [true]);
  assert.equal(rMulti.witness.originalSet, "Set(false)");
  assert.equal(rMulti.witness.mutatedSet, "Set(true)");

  // 2. Multi-line wrapped arguments + embedded tricky strings + Set(true, false) normalization
  const wrapped = [
    `> __LSQ_ORIG_${tok}__ Set(false)`,
    `> __LSQ_MUT_${tok}__ Set(true, false)`,
    `> __LSQ_ARGS_${tok}__ (`,
    `  "mutated: Set(true)",`,
    `  "second line"`,
    `)`,
    `> __LSQ_END_${tok}__ true`,
  ].join("\n");
  const rWrapped = parseExplainProbeOutput(wrapped, tok, 2);
  assert.equal(rWrapped.kind, "difference");
  assert.equal(rWrapped.witness.args, '(\n  "mutated: Set(true)",\n  "second line"\n)');
  assert.deepEqual(rWrapped.witness.mutatedAnswers, [false, true]);
  assert.equal(rWrapped.witness.mutatedSet, "Set(false, true)");

  // 3. 1-arg and 0-arg formatting
  const oneArg = [
    `> __LSQ_ORIG_${tok}__ Set(false)`,
    `> __LSQ_MUT_${tok}__ Set(true)`,
    `> __LSQ_ARGS_${tok}__ "only"`,
    `> __LSQ_END_${tok}__ true`,
  ].join("\n");
  const rOne = parseExplainProbeOutput(oneArg, tok, 1);
  assert.equal(rOne.kind, "difference");
  assert.equal(rOne.witness.args, '("only")');

  const zeroArg = [
    `> __LSQ_ORIG_${tok}__ Set(false)`,
    `> __LSQ_MUT_${tok}__ Set(true)`,
    `> __LSQ_ARGS_${tok}__ "()"`,
    `> __LSQ_END_${tok}__ true`,
  ].join("\n");
  const rZero = parseExplainProbeOutput(zeroArg, tok, 0);
  assert.equal(rZero.kind, "difference");
  assert.equal(rZero.witness.args, "()");

  // 4. Empty output -> none-observed; truncated without witness -> unavailable
  assert.deepEqual(parseExplainProbeOutput("", tok, 2, false), { kind: "none-observed" });
  assert.equal(parseExplainProbeOutput("noise\n", tok, 2, true).kind, "unavailable");

  // 5. Malformed / truncated / identical sets -> unavailable
  assert.equal(parseExplainProbeOutput(`> __LSQ_ORIG_${tok}__ Set(false)\n`, tok, 2).kind, "unavailable");
  assert.equal(
    parseExplainProbeOutput(
      `> __LSQ_ORIG_${tok}__ Set(false)\n> __LSQ_MUT_${tok}__ Set(false)\n> __LSQ_ARGS_${tok}__ (1, 2)\n> __LSQ_END_${tok}__ true`,
      tok,
      2,
    ).kind,
    "unavailable",
  );
  assert.equal(
    parseExplainProbeOutput(
      `> __LSQ_ORIG_${tok}__ Set(42)\n> __LSQ_MUT_${tok}__ Set(true)\n> __LSQ_ARGS_${tok}__ (1, 2)\n> __LSQ_END_${tok}__ true`,
      tok,
      2,
    ).kind,
    "unavailable",
  );
  assert.equal(parseExplainProbeOutput(`partial __LSQ_MUT_${tok}__ garbage`, tok, 2).kind, "unavailable");
});

// ── Self-contained 3-stage Runoff acceptance test ────────────

test("Runoff acceptance test: --explain distinguishes none-observed from difference across the 3 stages", (t) => {
  if (!hasQuint()) {
    t.skip("quint CLI unavailable");
    return;
  }

  withTempDir("lsq-runoff-explain-", (root) => {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const sourcePath = path.join(root, "src/tally.ts");
    const specPath = path.join(root, "specs/runoff.qnt");
    writeFileSync(sourcePath, RUNOFF_TALLY_FIXTURE);

    // Stage 0: Without --explain, `explanation` is omitted everywhere
    writeFileSync(specPath, buildRunoffSpec({ widerInputs: false, nonemptyRankingsInv: false }));
    const plainReport = mutateContracts({
      sourcePath,
      specPath,
      main: "runoff",
      invariant: "RunoffSafety",
      functions: ["canAcceptBallot"],
      maxSamples: 120,
      maxSteps: 20,
      seed: "0x42",
    });
    assert.equal(plainReport.baselineOk, true, plainReport.baselineError);
    assert.ok(plainReport.results.every(r => !("explanation" in r)), "explanation must be omitted without explain: true");

    // Stage 1: Original narrow inputs -> 2 of 5 killed, empty ranking survivor is `none-observed`
    const stage1 = mutateContracts({
      sourcePath,
      specPath,
      main: "runoff",
      invariant: "RunoffSafety",
      functions: ["canAcceptBallot"],
      maxSamples: 120,
      maxSteps: 20,
      seed: "0x42",
      explain: true,
    });
    assert.equal(stage1.baselineOk, true, stage1.baselineError);
    assert.equal(stage1.summary.total, 5);
    assert.equal(stage1.summary.killed, 2);
    assert.equal(stage1.summary.survived, 3);
    const s1Empty = stage1.results.find(r => r.clauseLabel === "canAcceptBallot[0.3]");
    assert.equal(s1Empty?.status, "survived");
    assert.equal(s1Empty?.explanation?.kind, "none-observed");
    assert.equal(s1Empty?.explanation?.helper, "canAcceptBallot_valid");
    assert.match(s1Empty?.explanation?.reason ?? "", /canAcceptBallot_valid/);
    assert.deepEqual(s1Empty?.explanation?.bounds, {
      mode: "simulate",
      backend: "typescript",
      maxSamples: 120,
      maxSteps: 20,
      seed: "0x42",
    });
    assert.ok(
      stage1.results.filter(r => r.status === "killed").every(r => r.explanation === undefined),
      "killed clauses must not carry survivor explanations",
    );

    // Stage 2: Wider inputs -> 4 of 5 killed; canAcceptBallot[0.3] survives with concrete `difference` witness
    writeFileSync(specPath, buildRunoffSpec({ widerInputs: true, nonemptyRankingsInv: false }));
    const stage2 = mutateContracts({
      sourcePath,
      specPath,
      main: "runoff",
      invariant: "RunoffSafety",
      functions: ["canAcceptBallot"],
      maxSamples: 120,
      maxSteps: 20,
      seed: "0x42",
      explain: true,
    });
    assert.equal(stage2.baselineOk, true, stage2.baselineError);
    assert.equal(stage2.summary.total, 5);
    assert.equal(stage2.summary.killed, 4);
    assert.equal(stage2.summary.survived, 1);
    const s2Empty = stage2.results.find(r => r.clauseLabel === "canAcceptBallot[0.3]");
    assert.equal(s2Empty?.status, "survived");
    assert.equal(s2Empty?.explanation?.kind, "difference");
    assert.equal(s2Empty?.explanation?.helper, "canAcceptBallot_valid");
    assert.deepEqual(s2Empty?.explanation?.witness.originalAnswers, [false]);
    assert.deepEqual(s2Empty?.explanation?.witness.mutatedAnswers, [true]);
    assert.equal(s2Empty?.explanation?.witness.originalSet, "Set(false)");
    assert.equal(s2Empty?.explanation?.witness.mutatedSet, "Set(true)");
    assert.match(s2Empty!.explanation!.witness.args, /\[\]/, "witness args should show empty ranking []");
    assert.match(s2Empty!.explanation!.witness.args, /Set\("A", "B", "C"\)/);

    // Verify CLI --explain text and --explain --json outputs (including with FORCE_COLOR=1!)
    const cliText = execFileSync(
      process.execPath,
      [
        CLI_DIST,
        "mutate",
        sourcePath,
        `--spec=${specPath}`,
        "--main=runoff",
        "--invariant=RunoffSafety",
        "--fn=canAcceptBallot",
        "--max-samples=120",
        "--max-steps=20",
        "--seed=0x42",
        "--explain",
      ],
      { encoding: "utf8", env: { ...process.env, FORCE_COLOR: "1" } },
    );
    assert.match(cliText, /\[survived\s+\]\s+canAcceptBallot\[0\.3\]/);
    assert.match(cliText, /Probed helper\s+canAcceptBallot_valid/);
    assert.match(cliText, /Evaluated arguments\s+\("open",/);
    assert.match(cliText, /Original answers\s+Set\(false\)/);
    assert.match(cliText, /Mutated answers\s+Set\(true\)/);
    assert.match(cliText, /RunoffSafety\s+no violation found within the simulation budget/);

    const cliJsonRaw = execFileSync(
      process.execPath,
      [
        CLI_DIST,
        "mutate",
        sourcePath,
        `--spec=${specPath}`,
        "--main=runoff",
        "--invariant=RunoffSafety",
        "--fn=canAcceptBallot",
        "--max-samples=120",
        "--max-steps=20",
        "--seed=0x42",
        "--explain",
        "--json",
      ],
      { encoding: "utf8" },
    );
    const cliJson = JSON.parse(cliJsonRaw) as MutationReport;
    const jsonEmpty = cliJson.results.find(r => r.clauseLabel === "canAcceptBallot[0.3]");
    assert.equal(jsonEmpty?.explanation?.kind, "difference");
    assert.equal(jsonEmpty?.explanation?.witness.originalSet, "Set(false)");
    assert.equal(jsonEmpty?.explanation?.witness.mutatedSet, "Set(true)");

    // Stage 3: Wider inputs + NonemptyRankingsInv -> 5 of 5 killed
    writeFileSync(specPath, buildRunoffSpec({ widerInputs: true, nonemptyRankingsInv: true }));
    const stage3 = mutateContracts({
      sourcePath,
      specPath,
      main: "runoff",
      invariant: "RunoffSafety",
      functions: ["canAcceptBallot"],
      maxSamples: 120,
      maxSteps: 20,
      seed: "0x42",
      explain: true,
    });
    assert.equal(stage3.baselineOk, true, stage3.baselineError);
    assert.equal(stage3.summary.total, 5);
    assert.equal(stage3.summary.killed, 5);
    assert.equal(stage3.summary.survived, 0);
  });
});

// ── Edge cases: widening Set(false)->Set(false,true), 0/1-arg, hygiene, --include, unavailable ─

test("mutate --explain handles nondeterministic widening, 0/1-arg, binder hygiene, --include, unused helpers, and unavailable helpers", (t) => {
  if (!hasQuint()) {
    t.skip("quint CLI unavailable");
    return;
  }

  withTempDir("lsq-explain-edge-", (root) => {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const sourcePath = path.join(root, "src/edge.ts");
    const specPath = path.join(root, "specs/edge.qnt");

    writeFileSync(
      sourcePath,
      [
        "export interface Pair { x: number; y: number; }",
        "",
        "export function _orig(n: number): boolean {",
        "  //@ ensures \\result === (n > 0)",
        "  return n > 0;",
        "}",
        "",
        "export function _mut(n: number): boolean {",
        "  //@ ensures \\result === (n < 10)",
        "  return n < 10;",
        "}",
        "",
        "export function valueOf(n: number): boolean {",
        "  //@ ensures \\result === (n > 0)",
        "  return n > 0;",
        "}",
        "",
        "// Multi-clause non-definitional boolean contract: dropping clause 1 widens Set(false) -> Set(false, true)",
        "export function checkTwo(_orig: number, _mut: number, _r: number): boolean {",
        "  //@ ensures \\result ==> (_orig > 0)",
        "  //@ ensures \\result ==> (_mut > 0)",
        "  return _orig > 0 && _mut > 0;",
        "}",
        "",
        "// 0-arg boolean function",
        "export function zeroArg(): boolean {",
        "  //@ ensures \\result === (true && false)",
        "  return false;",
        "}",
        "",
        "// 1-arg boolean function tested with tricky string & _orig/_mut/valueOf helper dependencies",
        "export function oneArg(msg: string): boolean {",
        "  //@ ensures \\result === (msg !== \"\" && valueOf(0) && _orig(1) && _mut(1))",
        "  return false;",
        "}",
        "",
        "// Unused boolean helper (never called in spec)",
        "export function unusedBool(x: number): boolean {",
        "  //@ ensures \\result === (x > 0 && x < 5)",
        "  return x > 0 && x < 5;",
        "}",
        "",
        "// Non-boolean bounded int oracle -> explain must report `unavailable` while keeping status `survived`",
        "export function clampInt(x: number): number {",
        "  //@ ensures \\result === 0 || \\result === 1",
        "  //@ ensures x > 0 ==> \\result === 1",
        "  return x > 0 ? 1 : 0;",
        "}",
        "",
        "// Record candidate helper -> explain must report `unavailable` while keeping status `survived`",
        "export function copyPair(a: Pair): Pair {",
        "  //@ ensures \\result.x === a.x",
        "  //@ ensures \\result.y === a.y",
        "  return a;",
        "}",
        "",
      ].join("\n"),
    );

    writeFileSync(
      specPath,
      [
        "module edge {",
        '  import edge_contracts.* from "../src/edge.contracts"',
        "  var count: int",
        "  action init = { count' = 0 }",
        "  action step = {",
        "    nondet a = checkTwo_valid(1, 0, 5).oneOf()",
        "    nondet z = zeroArg_valid.oneOf()",
        '    nondet o = oneArg_valid("tricky, mutated: Set(true), long padding to make sure multi-line or long strings survive cleanly").oneOf()',
        "    nondet c = clampInt_valid(0).oneOf()",
        "    nondet p = copyPair_candidates({ x: 1, y: 2 }).oneOf()",
        "    count' = if (a or z or o or c >= 0 or p.x >= 0) count + 1 else count",
        "  }",
        "  val Inv = count >= 0",
        "}",
        "",
      ].join("\n"),
    );

    const report = mutateContracts({
      sourcePath,
      specPath,
      main: "edge",
      invariant: "Inv",
      include: ["checkTwo", "zeroArg", "oneArg", "unusedBool", "clampInt", "copyPair"],
      candidates: ["copyPair"],
      functions: ["checkTwo", "zeroArg", "oneArg", "unusedBool", "clampInt", "copyPair"],
      maxSamples: 5,
      maxSteps: 3,
      seed: "0x42",
      explain: true,
    });

    assert.equal(report.baselineOk, true, report.baselineError);
    assert.equal(report.summary.emitError, 0);
    // Dropping clampInt[0] removes its finite int domain bound, so clampInt_valid is omitted -> expected typecheck-error
    assert.equal(report.summary.typecheckError, 1);
    assert.equal(report.results.find(r => r.fn === "clampInt" && r.clauseIndex === 0)?.status, "typecheck-error");
    assert.equal(report.summary.runtimeError, 0);

    // 1. Non-definitional widening Set(false) -> Set(false, true) + _orig/_mut/_r parameter hygiene
    const checkTwo1 = report.results.find(r => r.fn === "checkTwo" && r.clauseIndex === 1);
    assert.equal(checkTwo1?.status, "survived");
    assert.equal(checkTwo1?.explanation?.kind, "difference");
    assert.equal(checkTwo1?.explanation?.witness.args, "(1, 0, 5)");
    assert.deepEqual(checkTwo1?.explanation?.witness.originalAnswers, [false]);
    assert.deepEqual(checkTwo1?.explanation?.witness.mutatedAnswers, [false, true]);
    assert.equal(checkTwo1?.explanation?.witness.originalSet, "Set(false)");
    assert.equal(checkTwo1?.explanation?.witness.mutatedSet, "Set(false, true)");

    // 2. 0-arg boolean function
    const zero1 = report.results.find(r => r.fn === "zeroArg" && r.subClauseIndex === 1);
    assert.equal(zero1?.status, "survived");
    assert.equal(zero1?.explanation?.kind, "difference");
    assert.equal(zero1?.explanation?.witness.args, "()");
    assert.equal(zero1?.explanation?.witness.originalSet, "Set(false)");
    assert.equal(zero1?.explanation?.witness.mutatedSet, "Set(true)");

    // 3. 1-arg boolean function with tricky string + --include keeping `valueOf` in closure when its only call site is dropped!
    const one1 = report.results.find(r => r.fn === "oneArg" && r.subClauseIndex === 1);
    assert.equal(one1?.status, "survived");
    assert.equal(one1?.explanation?.kind, "difference");
    assert.match(one1!.explanation!.witness.args, /^\("tricky, mutated: Set\(true\),/);
    assert.equal(one1?.explanation?.witness.originalSet, "Set(false)");
    assert.equal(one1?.explanation?.witness.mutatedSet, "Set(true)");

    // 4. Unused boolean helper -> none-observed (explicitly naming the probed _valid helper)
    const unused0 = report.results.find(r => r.fn === "unusedBool" && r.subClauseIndex === 0);
    assert.equal(unused0?.status, "survived");
    assert.equal(unused0?.explanation?.kind, "none-observed");
    assert.equal(unused0?.explanation?.helper, "unusedBool_valid");
    assert.match(unused0?.explanation?.reason ?? "", /unusedBool_valid/);

    // 5. Non-boolean bounded int oracle -> unavailable (status preserved as survived)
    const clamp1 = report.results.find(r => r.fn === "clampInt" && r.clauseIndex === 1);
    assert.equal(clamp1?.status, "survived");
    assert.equal(clamp1?.explanation?.kind, "unavailable");
    assert.match(clamp1!.explanation!.reason, /Boolean _valid/);

    // 6. Record candidate helper -> unavailable (status preserved as survived)
    const pair0 = report.results.find(r => r.fn === "copyPair" && r.clauseIndex === 0);
    assert.equal(pair0?.status, "survived");
    assert.equal(pair0?.explanation?.kind, "unavailable");
    assert.match(pair0!.explanation!.reason, /Boolean _valid/);
  });
});

// ── Resilience: probe I/O failures never abort the mutation report ─

test("explainSurvivingMutation catches disk-full / I/O failures cleanly without leaking fds or throwing", () => {
  withTempDir("lsq-explain-io-", (root) => {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const sourcePath = path.join(root, "src/simple.ts");
    const contractsPath = path.join(root, "src/simple.contracts.qnt");
    const specPath = path.join(root, "specs/simple.qnt");

    writeFileSync(
      sourcePath,
      [
        "export function ok(x: number): boolean {",
        "  //@ ensures \\result === (x > 0 && x < 10)",
        "  return x > 0 && x < 10;",
        "}",
        "",
      ].join("\n"),
    );
    writeFileSync(
      specPath,
      [
        "module simple {",
        '  import simple_contracts.* from "../src/simple.contracts"',
        "  var flag: bool",
        "  action init = { flag' = true }",
        "  action step = { nondet v = ok_valid(5).oneOf(); flag' = v }",
        "  val Inv = flag or not(flag)",
        "}",
        "",
      ].join("\n"),
    );

    const typed = loadTypedInfo(sourcePath, { bodies: true });
    const fn = typed.functions[0];
    const baseParams = {
      absSource: sourcePath,
      absSpec: specPath,
      absContracts: contractsPath,
      fn,
      mutated: typed,
      baselineOracles: new Set(["ok"]),
      mutatedOracles: new Set(["ok"]),
      mutEmitOpts: {},
      main: "simple",
      invariant: "Inv",
      mode: "simulate" as const,
      backend: "typescript" as const,
      verifier: "apalache" as const,
      maxSamples: 5,
      maxSteps: 3,
      seed: "0x42",
    };

    // 1. Sandbox creation fails (e.g. ENOSPC) -> returns unavailable without throwing
    const rSandbox = explainSurvivingMutation({
      ...baseParams,
      io: {
        createSandbox: () => {
          throw Object.assign(new Error("ENOSPC: no space left on device"), { code: "ENOSPC" });
        },
      },
    });
    assert.equal(rSandbox.kind, "unavailable");
    assert.equal(rSandbox.helper, "ok_valid");
    assert.match(rSandbox.reason, /ENOSPC/);

    // 2. Second openFile fails (stderr log ENOSPC) -> closes already-opened stdout fd and returns unavailable
    if (hasQuint()) {
      let opens = 0;
      const closedFds: number[] = [];
      const rOpen2 = explainSurvivingMutation({
        ...baseParams,
        io: {
          openFile: () => {
            opens++;
            if (opens === 1) return 4242;
            throw Object.assign(new Error("ENOSPC: no space left on device"), { code: "ENOSPC" });
          },
          closeFile: (fd) => {
            closedFds.push(fd);
          },
        },
      });
      assert.equal(rOpen2.kind, "unavailable");
      assert.equal(rOpen2.helper, "ok_valid");
      assert.match(rOpen2.reason, /ENOSPC/);
      assert.deepEqual(closedFds, [4242], "must close first opened fd when second open fails");

      // 3. Reading probe output fails (EIO) -> returns unavailable without throwing
      const rRead = explainSurvivingMutation({
        ...baseParams,
        io: {
          readPrefix: () => {
            throw Object.assign(new Error("EIO: i/o error reading probe log"), { code: "EIO" });
          },
        },
      });
      assert.equal(rRead.kind, "unavailable");
      assert.equal(rRead.helper, "ok_valid");
      assert.match(rRead.reason, /EIO/);
    }
  });
});

test("createMutationSandbox cleans up partial temp directory when copying fails", () => {
  const uniquePrefix = `lsq-sandbox-cleanup-${process.pid}-${Date.now()}-`;
  withTempDir("lsq-missing-spec-", (root) => {
    const missingSpec = path.join(root, "does-not-exist", "spec.qnt");
    const contracts = path.join(root, "src", "c.contracts.qnt");
    assert.throws(() => createMutationSandbox(missingSpec, contracts, uniquePrefix));
    const leftovers = readdirSync(tmpdir()).filter(name => name.startsWith(uniquePrefix));
    assert.deepEqual(leftovers, [], `expected failed sandbox to be removed, found: ${leftovers.join(", ")}`);
  });
});

test("mutate --explain probes parameterized Boolean _valid helpers with model_<fn>", (t) => {
  if (!hasQuint()) {
    t.skip("quint CLI unavailable");
    return;
  }

  withTempDir("lsq-explain-param-", (root) => {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const sourcePath = path.join(root, "src/param_bool.ts");
    const specPath = path.join(root, "specs/param_bool.qnt");

    writeFileSync(
      sourcePath,
      [
        "export function pick(n: number): number {",
        "  //@ ensures 0 <= \\result && \\result <= 1",
        "  return n === 0 ? 0 : 1;",
        "}",
        "",
        "export function checkPick(n: number, extra: number): boolean {",
        "  //@ ensures \\result === (pick(n) === 0 && extra > 0)",
        "  return pick(n) === 0 && extra > 0;",
        "}",
        "",
      ].join("\n"),
    );

    writeFileSync(
      specPath,
      [
        "module param_bool {",
        '  import param_bool_contracts.* from "../src/param_bool.contracts"',
        "  pure def actualPick(n: int): int = if (n == 0) 0 else 1",
        "  var count: int",
        "  action init = { count' = 0 }",
        "  action step = {",
        "    nondet ok = checkPick_valid(actualPick, 0, 0).oneOf()",
        "    count' = if (ok) count + 1 else count",
        "  }",
        "  val Inv = count >= 0",
        "}",
        "",
      ].join("\n"),
    );

    const report = mutateContracts({
      sourcePath,
      specPath,
      main: "param_bool",
      invariant: "Inv",
      functions: ["checkPick"],
      maxSamples: 5,
      maxSteps: 3,
      seed: "0x42",
      explain: true,
    });
    assert.equal(report.baselineOk, true, report.baselineError);
    assert.equal(report.summary.total, 2);
    // Dropping pick(n) === 0 removes model_pick from checkPick_valid -> expected typecheck-error
    const dropPick = report.results.find(r => r.subClauseIndex === 0);
    assert.equal(dropPick?.status, "typecheck-error");
    // Dropping extra > 0 keeps model_pick, survives Inv, and --explain captures the witness!
    const dropExtra = report.results.find(r => r.subClauseIndex === 1);
    assert.equal(dropExtra?.status, "survived");
    assert.equal(dropExtra?.explanation?.kind, "difference");
    assert.equal(dropExtra?.explanation?.helper, "checkPick_valid");
    assert.equal(dropExtra?.explanation?.witness.args, "(0, 0)");
    assert.equal(dropExtra?.explanation?.witness.originalSet, "Set(false)");
    assert.equal(dropExtra?.explanation?.witness.mutatedSet, "Set(true)");
  });
});
