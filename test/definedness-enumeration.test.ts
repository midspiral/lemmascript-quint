import { test, type TestContext } from "node:test";
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { emitQuint, emitQuintFile, loadTypedInfo, mutateContracts, QuintEmitError } from "../src/index.js";
import { emitQuintWithMetadata } from "../src/emit.js";
import { isQuintViolationOutput } from "../src/mutate.js";
import { TRUSTED_CTX, loweredAtom } from "../src/definedness.js";
import { factorPrefix, planQuantifierDomain, planResultDomain, type EnumerationOps } from "../src/enumeration.js";
import { BinderFactory, qGlobal, qInt, qMethod, qBinop, type QExpr } from "../src/quint-ir.js";
import type { TExpr } from "../src/typed-info.js";

function hasQuint(): boolean {
  return spawnSync("quint", ["--version"]).status === 0;
}

function fixture(t: TestContext, source: string) {
  const cwd = mkdtempSync(path.join(tmpdir(), "lq-def-"));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const src = path.join(cwd, "item.ts");
  writeFileSync(src, "//@ backend dafny\n" + source);
  return { cwd, src };
}

function isBackendUnavailable(stdout: string, stderr: string): boolean {
  const combined = stdout + "\n" + stderr;
  if (
    isQuintViolationOutput(stdout, stderr) ||
    /\[violation\]|invariant.*violated|found an issue|found a counterexample|outcome is:\s*counterexample/i.test(
      combined,
    )
  ) {
    return false;
  }
  return /spawn\s+(?:EPERM|ENOENT|EACCES)|failed to download|failed to fetch|ENOTFOUND|ECONNREFUSED|ETIMEDOUT|unable to locate a java runtime|no java runtime|java:.*not found|not installed/i.test(
    combined,
  );
}

function runQuintCheck(
  t: TestContext,
  source: string,
  checks: string,
  opts?: { backends?: ("typescript" | "rust")[]; emitOpts?: Parameters<typeof emitQuintFile>[2] },
): string {
  const { cwd, src } = fixture(t, source);
  const qnt = emitQuintFile(loadTypedInfo(src, { bodies: true }), "item.ts", opts?.emitOpts);
  if (!hasQuint()) {
    t.skip("Quint unavailable");
    return qnt;
  }
  writeFileSync(path.join(cwd, "item.contracts.qnt"), qnt);
  writeFileSync(
    path.join(cwd, "probe.qnt"),
    `module probe {\n  import item_contracts.* from "./item.contracts"\n${checks}\n}\n`,
  );
  for (const backend of opts?.backends ?? ["typescript"]) {
    const res = spawnSync("quint", ["test", "probe.qnt", `--backend=${backend}`, "--seed=0x42"], {
      cwd,
      encoding: "utf8",
    });
    if (backend === "rust" && res.status !== 0 && isBackendUnavailable(res.stdout, res.stderr)) {
      continue;
    }
    assert.equal(res.status, 0, `quint test (${backend}) failed:\n${res.stdout}\n${res.stderr}`);
  }
  return qnt;
}

// ── 1. Direct algebra unit tests ────────────────────────────

test("enumeration algebra reuses already-lowered expressions without re-traversing bounds", () => {
  const binders = new BinderFactory();
  const loweredNodes: TExpr[] = [];
  const xsVar: TExpr = { kind: "var", name: "xs", ty: { kind: "array", elem: { kind: "int" } } };
  const xsLen: TExpr = { kind: "field", obj: xsVar, field: "length", ty: { kind: "int" } };
  const zero: TExpr = { kind: "num", value: 0, ty: { kind: "int" } };
  const iVar: TExpr = { kind: "var", name: "i", ty: { kind: "int" } };

  const mentionsVar = (e: TExpr, v: string): boolean => {
    if (e.kind === "var") return e.name === v;
    if (e.kind === "binop") return mentionsVar(e.left as TExpr, v) || mentionsVar(e.right as TExpr, v);
    if (e.kind === "field") return mentionsVar(e.obj as TExpr, v);
    return false;
  };

  const lowerMock = (e: TExpr): ReturnType<EnumerationOps["lower"]> => {
    loweredNodes.push(e);
    if (e.kind === "var") return loweredAtom(qGlobal(e.name as string));
    if (e.kind === "num") return loweredAtom(qInt(String(e.value)));
    if (e.kind === "field" && e.field === "length") {
      const o = lowerMock(e.obj as TExpr);
      return { ...o, expr: qMethod(o.expr, "length", []) };
    }
    if (e.kind === "binop") {
      const l = lowerMock(e.left as TExpr);
      const r = lowerMock(e.right as TExpr);
      return { expr: qBinop(e.op as string, l.expr, r.expr), wf: null, isTotal: true, untrusted: false };
    }
    throw new Error(`unexpected mock expr ${e.kind}`);
  };

  const ops: EnumerationOps = { lower: lowerMock, mentionsVar, binders };
  const guard: TExpr = {
    kind: "binop",
    op: "&&",
    left: { kind: "binop", op: "<=", left: zero, right: iVar, ty: { kind: "bool" } },
    right: { kind: "binop", op: "<", left: iVar, right: xsLen, ty: { kind: "bool" } },
    ty: { kind: "bool" },
  };

  const plan = planQuantifierDomain("i", { kind: "int" }, guard, TRUSTED_CTX, ops);
  assert.ok(plan);
  assert.equal(plan.nonNegativeGuaranteed, true);
  assert.deepEqual(plan.residual, []);
  // `zero` lowered once, `xsVar` lowered once (NOT twice via xsLen + xsVar!).
  assert.equal(loweredNodes.filter(n => n === zero).length, 1);
  assert.equal(loweredNodes.filter(n => n === xsVar).length, 1);
  assert.equal(loweredNodes.filter(n => n === xsLen).length, 0);

  // Prefix factoring law: unfactored partial binder-free conjunct blocks later total factoring.
  const xsIdx: TExpr = { kind: "index", obj: xsVar, idx: zero, ty: { kind: "int" } };
  const c0: TExpr = { kind: "binop", op: "!==", left: iVar, right: zero, ty: { kind: "bool" } };
  const c1: TExpr = { kind: "binop", op: ">", left: xsIdx, right: zero, ty: { kind: "bool" } };
  const c2: TExpr = { kind: "binop", op: ">", left: xsLen, right: zero, ty: { kind: "bool" } };
  const factored = factorPrefix("i", [c0, c1, c2], mentionsVar);
  assert.deepEqual(factored.prefixExprs, []);
  assert.deepEqual(factored.rest, [c0, c1, c2]);

  // Leading partial conjuncts cross nothing and move into prefix in order.
  const leading = factorPrefix("i", [c2, c1, c0], mentionsVar);
  assert.deepEqual(leading.prefixExprs, [c2, c1]);
  assert.deepEqual(leading.rest, [c0]);

  // Result domain for bool returns Set(true, false) without calling ops.lower.
  loweredNodes.length = 0;
  const boolDom = planResultDomain({ kind: "bool" }, [], ops);
  assert.ok(boolDom);
  assert.equal(loweredNodes.length, 0);
  const _checkQExpr: QExpr = boolDom.expr;
  assert.equal(_checkQExpr.kind, "call");
});

// ── 2. Obligation 2 fail-closed rejections ──────────────────

test("Obligation 2 rejects quantifiers that skip partial operations or cross partial prefixes/disjunctions", t => {
  const cases: { name: string; source: string }[] = [
    {
      name: "partial array read before both bounds (main 287c9ec bug)",
      source: String.raw`
export function check(xs: number[]): boolean {
  //@ ensures \result ==> forall(i, xs[i] > 0 && 0 <= i && i < xs.length ==> xs[i] < 10)
  return false;
}
`,
    },
    {
      name: "partial array read between lower and upper bounds",
      source: String.raw`
export function check(xs: number[]): boolean {
  //@ ensures \result ==> forall(i, 0 <= i && xs[i] > 0 && i < xs.length ==> xs[i] < 10)
  return false;
}
`,
    },
    {
      name: "prefix factoring blocked by unfactored partial binder-free conjunct",
      source: String.raw`
export function firstOf(xs: number[]): number {
  //@ requires xs.length > 0
  //@ ensures \result === xs[0]
  return xs[0];
}
export function check(xs: number[], skip: number): boolean {
  //@ ensures \result ==> forall(i, i !== skip && xs[0] > 0 && xs.length > 0 && i === firstOf(xs) ==> i > 0)
  return false;
}
`,
    },
    {
      name: "partial domain in non-bool quantifier disjunction",
      source: String.raw`
export function check(xs: number[]): boolean {
  //@ ensures \result ==> forall(i, (xs.length > 0 && i === xs[0]) || i === 5 ==> i >= 0)
  return false;
}
`,
    },
    {
      name: "non-total branch prefix in quantifier disjunction",
      source: String.raw`
export function check(xs: number[]): boolean {
  //@ ensures \result ==> forall(i, i === 5 || (xs[0] > 0 && 0 <= i && i < xs.length) ==> i >= 0)
  return false;
}
`,
    },
  ];

  for (const c of cases) {
    const { src } = fixture(t, c.source);
    const res = emitQuint(loadTypedInfo(src, { bodies: true }), "item.ts");
    assert.ok(
      res.diagnostics.some(d => d.severity === "error" && d.fn === "check"),
      `${c.name}: expected strict emission error`,
    );
    assert.ok(!res.emitted.oracles.includes("check"), `${c.name}: check_valid must not be emitted`);
  }
});

// ── 3. Obligation 1 vs 2, Boolean binders, and Disjunctions ─

test("Obligation 1 vs 2, Boolean binders, guarded _valid domains, and disjunctions execute cleanly", t => {
  runQuintCheck(
    t,
    String.raw`
export function firstOf(xs: number[]): number {
  //@ requires xs.length > 0
  //@ ensures \result === xs[0]
  return xs[0];
}

// Obligation 1: partial read before total bounds is sound for _valid (filters through full ordered _ensures).
export function findPos(xs: number[]): number {
  //@ ensures xs[\result] > 0
  //@ ensures 0 <= \result && \result < xs.length
  return 0;
}

// Multi-clause guarded partial _valid domain.
export function headIfNonEmpty(xs: number[]): number {
  //@ ensures xs.length > 0
  //@ ensures \result === xs[0]
  return xs[0];
}

// Empty-prefix partial _valid domain (0 <= r && r === xs[0] -> Set() on []).
export function nonNegHead(xs: number[]): number {
  //@ ensures 0 <= \result && \result === xs[0]
  return xs[0];
}

// Speculative union branch with total prefix flag (must not crash on ([], true)).
export function flagOrHead(xs: number[], flag: boolean): number {
  //@ ensures \result === 0 || (flag && \result === xs[0])
  return 0;
}

// Total-cover disjunction (prefers {0, 1} and lets ordered _ensures return {0} on []).
export function zeroOrOneIfPos(xs: number[]): number {
  //@ ensures \result === 0 || (xs[0] > 0 && \result === 1)
  return 0;
}

// Boolean quantifier binder enumerated directly over Set(true, false).
export function boolDisj(flags: ReadonlySet<boolean>, flag: boolean, xs: boolean[]): boolean {
  //@ ensures \result ==> exists(b: boolean, flags.has(b) || (flag && b === xs[0]))
  return false;
}

export function boolForallBare(flag: boolean): boolean {
  //@ ensures \result === forall(b: boolean, b || !b || flag)
  return true;
}

// Guarded lower bound stays at index 0 while total upper bound crosses i !== skip.
export function boundedFromHead(xs: number[], skip: number, n: number): boolean {
  //@ ensures \result ==> forall(i, xs.length > 0 && xs[0] <= i && i !== skip && i < n ==> i >= 0)
  return false;
}
`,
    `
  run obligation1Test =
    findPos_valid([]) == Set() and
    findPos_valid([0, 5, -1, 3]) == Set(1, 3)

  run multiClauseGuardedTest =
    headIfNonEmpty_valid([]) == Set() and
    headIfNonEmpty_valid([7]) == Set(7)

  run emptyPrefixPartialTest =
    nonNegHead_valid([]) == Set() and
    nonNegHead_valid([-2]) == Set() and
    nonNegHead_valid([9]) == Set(9)

  run flagOrHeadTest =
    flagOrHead_valid([], true) == Set(0) and
    flagOrHead_valid([], false) == Set(0) and
    flagOrHead_valid([42], true) == Set(0, 42) and
    flagOrHead_valid([42], false) == Set(0)

  run zeroOrOneIfPosTest =
    zeroOrOneIfPos_valid([]) == Set(0) and
    zeroOrOneIfPos_valid([-1]) == Set(0) and
    zeroOrOneIfPos_valid([5]) == Set(0, 1)

  run boolBinderTest =
    boolDisj_valid(Set(false, true), true, []) == Set(false, true) and
    boolDisj_valid(Set(false), true, []) == Set(false) and
    boolDisj_valid(Set(false), false, []) == Set(false, true) and
    boolForallBare_valid(false) == Set(true)

  run guardedLowerCrossSkipTest =
    boundedFromHead_valid([], 3, 5) == Set(false, true) and
    boundedFromHead_valid([2], 3, 5) == Set(false, true) and
    boundedFromHead_valid([-1], 3, 5) == Set(false)
`,
    { backends: ["typescript", "rust"] },
  );
});

test("speculative _valid branch threads model params of callee_requires without polluting input-only _ensures", t => {
  const { cwd, src } = fixture(
    t,
    String.raw`
export function threshold(): number {
  //@ ensures 1 <= \result && \result <= 3
  return 1;
}
export function readAbove(xs: number[], i: number): number {
  //@ requires 0 <= i && i < xs.length && xs.length >= threshold()
  //@ ensures \result === xs[i]
  return xs[i];
}
export function inputOnly(xs: number[]): boolean {
  //@ requires xs.length > 0
  //@ ensures \result === (readAbove(xs, 0) > 0)
  return readAbove(xs, 0) > 0;
}
export function guardedFirst(xs: number[]): number {
  //@ ensures (xs.length > 0 && \result === readAbove(xs, 0)) || (xs.length === 0 && \result === 0)
  return xs.length > 0 ? readAbove(xs, 0) : 0;
}
`,
  );
  const res = emitQuint(loadTypedInfo(src, { bodies: true }), "item.ts");
  assert.deepEqual(res.diagnostics, []);
  // Input-only `inputOnly_ensures` must NOT gain a spurious `model_threshold` parameter.
  assert.equal(res.emitted.parameters.inputOnly_ensures, undefined);
  // `guardedFirst_valid` uses `readAbove_requires` under full definedness, so it receives `model_threshold`.
  assert.deepEqual(res.emitted.parameters.guardedFirst_valid, ["threshold"]);

  if (!hasQuint()) {
    t.skip("Quint unavailable");
    return;
  }
  writeFileSync(path.join(cwd, "item.contracts.qnt"), res.code);
  writeFileSync(
    path.join(cwd, "probe.qnt"),
    `module probe {
  import item_contracts.* from "./item.contracts"
  run modelThreadingTest =
    guardedFirst_valid(2, []) == Set(0) and
    guardedFirst_valid(2, [9]) == Set() and
    guardedFirst_valid(2, [9, 10]) == Set(9) and
    inputOnly_valid([5]) == Set(true)
}
`,
  );
  execFileSync("quint", ["test", "probe.qnt", "--backend=typescript", "--seed=0x42"], {
    cwd,
    stdio: "pipe",
  });
});

// ── 4. Definedness invariants ───────────────────────────────

test("always-guarded _ensures is invariant to --candidates and guards non-_valid contracts, nat params, control dep, and repeatVal", t => {
  const recSrc = String.raw`
export interface Pick {
  ok: boolean;
  idx: number;
}
export function pickSlot(xs: number[]): Pick {
  //@ ensures \result.ok === (xs.length > 0)
  //@ ensures \result.idx === 0
  //@ ensures \result.ok ==> xs[\result.idx] > 0
  return { ok: xs.length > 0, idx: 0 };
}
`;
  const { src: recPath } = fixture(t, recSrc);
  const typedRec = loadTypedInfo(recPath, { bodies: true });
  const withoutCand = emitQuint(typedRec, "item.ts");
  const withCand = emitQuint(typedRec, "item.ts", { candidates: ["pickSlot"] });
  assert.deepEqual(withoutCand.diagnostics, []);
  assert.deepEqual(withCand.diagnostics, []);

  const extractEnsures = (code: string, name: string): string => {
    const m = code.match(new RegExp(`  pure def ${name}_ensures\\([\\s\\S]*?\\n\\n`));
    assert.ok(m, `missing ${name}_ensures`);
    return m[0];
  };
  assert.equal(
    extractEnsures(withoutCand.code, "pickSlot"),
    extractEnsures(withCand.code, "pickSlot"),
    "_ensures must be byte-identical with and without --candidates",
  );

  runQuintCheck(
    t,
    String.raw`
export interface NatBox {
  idx: number //@ type nat
}
export type NatAlias = number //@ type nat
export type NatChoice =
  | { tag: "none" }
  | { tag: "some"; k: number /*@ type nat */ };

export function wrapList(x: number): number[] {
  //@ ensures \result[0] === x
  return [x];
}

// Cross-clause control dependence: \result in clause 0 controls input-only xs[0] in clause 1.
export function crossClause(xs: number[]): boolean {
  //@ ensures \result
  //@ ensures xs[0] > 0
  return xs.length > 0 && xs[0] > 0;
}

// Mixed trusted + speculative arguments: callee checks ALL nat params (including x) before requires.
export function readNat(xs: number[], a: number, b: number): number {
  //@ type a nat
  //@ requires a < xs.length && xs[a] > b
  //@ ensures \result === xs[a]
  return xs[a];
}

export function callMixed(xs: number[], x: number): number {
  //@ ensures 0 <= \result && \result <= 2
  //@ ensures readNat(xs, x, \result) > 0
  return 0;
}

export function readBox(xs: number[], box: NatBox, extra: number): number {
  //@ requires box.idx < xs.length && xs[box.idx] > extra
  //@ ensures \result === xs[box.idx]
  return xs[box.idx];
}

export function callBox(xs: number[], box: NatBox): number {
  //@ ensures 0 <= \result && \result <= 1
  //@ ensures readBox(xs, box, \result) > 0
  return 0;
}

export function readArrNat(ns: number[], offset: number): number {
  //@ type ns nat[]
  //@ requires ns.length > 0
  //@ ensures \result === ns[0] + offset
  return ns[0] + offset;
}

export function callArrNat(ns: number[]): number {
  //@ ensures 0 <= \result && \result <= 1
  //@ ensures readArrNat(ns, \result) >= 0
  return 0;
}

// Prefix + domain untrusted propagation into input-only quantifier body.
export function prefixUntrusted(xs: number[]): boolean {
  //@ ensures forall(i, \result && i === 0 ==> xs[0] > 0)
  return false;
}

export function domainUntrusted(xs: number[]): number {
  //@ ensures 0 <= \result && \result <= 2
  //@ ensures forall(i, 0 <= i && i < \result ==> xs[0] > 0)
  return 0;
}

// Safe repeatList fold on negative n (previously range(0, -1) yielded [0] in TS!).
export function repeatVal(n: number, v: number): number[] {
  //@ requires n >= 0
  //@ decreases n
  if (n === 0) return [];
  return [v, ...repeatVal(n - 1, v)];
}
`,
    `
  run listEnsuresGuardedTest =
    not(wrapList_ensures(1, [])) and
    wrapList_ensures(1, [1]) and
    not(wrapList_ensures(1, [2]))

  run crossClauseControlDepTest =
    crossClause_valid([]) == Set() and
    crossClause_valid([5]) == Set(true) and
    crossClause_valid([-1]) == Set()

  run allNatParamsSpeculativeTest =
    callMixed_valid([10], -1) == Set() and
    callMixed_valid([10], 0) == Set(0, 1, 2) and
    callBox_valid([10], { idx: -1 }) == Set() and
    callBox_valid([10], { idx: 0 }) == Set(0, 1) and
    callArrNat_valid([-5]) == Set() and
    callArrNat_valid([5]) == Set(0, 1)

  run quantifierControlPropagationTest =
    prefixUntrusted_valid([]) == Set(false) and
    prefixUntrusted_valid([3]) == Set(false, true) and
    domainUntrusted_valid([]) == Set(0) and
    domainUntrusted_valid([3]) == Set(0, 1, 2)

  run safeRepeatValTest =
    repeatVal(-1, 7) == [] and
    repeatVal(-5, 7) == [] and
    repeatVal(0, 7) == [] and
    repeatVal(3, 7) == [7, 7, 7]
`,
    { backends: ["typescript", "rust"] },
  );
});

// ── 5. Intrinsic nat bounds ─────────────────────────────────

test("intrinsic nat zero supports upper-only bounds, shifted negative offsets, and residual partial lower tests", t => {
  const qnt = runQuintCheck(
    t,
    String.raw`
export function allPosNat(xs: number[]): boolean {
  //@ ensures \result === forall(i: nat, i < xs.length ==> xs[i] > 0)
  return true;
}

export function hasTwoNat(n: number): boolean {
  //@ ensures \result === exists(i: nat, i <= n && i === 2)
  return n >= 2;
}

export function shiftedNat(n: number, k: number): boolean {
  //@ ensures \result === exists(i: nat, i + k <= n && i === 4)
  return 4 + k <= n;
}

export function pickUpTo(n: number): number {
  //@ type \result nat
  //@ ensures \result <= n
  return 0;
}

export function natUpperBeforePartialLower(xs: number[], n: number): boolean {
  //@ ensures \result ==> forall(i: nat, i < n && xs[0] <= i ==> i >= 0)
  return true;
}

export function exactNat(n: number): number {
  //@ type \result nat
  //@ ensures \result <= n && n <= \result
  return n;
}

//@ type nat
export type NatAlias = number;

export type BoolAlias = boolean;

export type NumList = number[];

export function allPositiveNatAlias(xs: number[]): boolean {
  //@ ensures \result === forall(i: NatAlias, (xs.includes(i) || i === 0) ==> i >= 0)
  return true;
}

export function pickNatAlias(n: number): NatAlias {
  //@ ensures -1 <= \result && \result <= n
  return 0;
}

export function pickNatAliasUpper(n: number): NatAlias {
  //@ ensures \result <= n
  return 0;
}

export function allPosListAlias(xs: NumList): boolean {
  //@ ensures \result === forall(i: NatAlias, i < xs.length ==> xs[i] > 0)
  return true;
}

export function boolAliasDisj(flags: ReadonlySet<boolean>, flag: boolean, xs: boolean[]): boolean {
  //@ ensures \result ==> exists(b: BoolAlias, flags.has(b) || (flag && b === xs[0]))
  return false;
}

//@ type nat[]
export type Nats = number[];

export function allFirst(xs: number[][]): boolean {
  //@ ensures \result === forall(a: Nats, (xs.includes(a) || a === [0]) ==> a.length === 0 || a[0] >= 0)
  return true;
}

export function natLt(n: number): boolean {
  //@ ensures \result === forall(i: nat, i < n ==> false)
  return n <= 0;
}

export function strictLo(lo: number, hi: number): boolean {
  //@ ensures \result === forall(i, lo < i && i <= hi ==> false)
  return lo >= hi;
}

export function strictBoth(lo: number, hi: number): boolean {
  //@ ensures \result === forall(i, lo < i && i < hi ==> false)
  return lo >= hi;
}

export function divLeftUntrusted(b: number): number {
  //@ ensures 0 <= \result && \result <= 2
  //@ ensures \result % b === 0
  return 0;
}
`,
    `
  pure val MIN = -9223372036854775807 - 1
  pure val MAX = 9223372036854775807

  run upperOnlyNatTest =
    allPosNat_valid([]) == Set(true) and
    allPosNat_valid([1, 2]) == Set(true) and
    allPosNat_valid([1, 0]) == Set(false) and
    hasTwoNat_valid(1) == Set(false) and
    hasTwoNat_valid(2) == Set(true) and
    shiftedNat_valid(2, -2) == Set(true) and
    shiftedNat_valid(1, -2) == Set(false) and
    pickUpTo_valid(-1) == Set() and
    pickUpTo_valid(2) == Set(0, 1, 2) and
    natUpperBeforePartialLower_valid([], 0) == Set(false, true) and
    natUpperBeforePartialLower_valid([], 2) == Set(false) and
    natUpperBeforePartialLower_valid([1], 2) == Set(false, true)

  run exactNatPerfTest =
    exactNat_valid(200000) == Set(200000) and
    exactNat_valid(-1) == Set()

  run aliasResolutionTest =
    allPositiveNatAlias_valid([-1]) == Set(true) and
    allPositiveNatAlias_valid([-1, 3]) == Set(true) and
    pickNatAlias_valid(1) == Set(0, 1) and
    pickNatAliasUpper_valid(2) == Set(0, 1, 2) and
    allPosListAlias_valid([1, 2]) == Set(true) and
    allPosListAlias_valid([1, 0]) == Set(false) and
    boolAliasDisj_valid(Set(false, true), true, []) == Set(false, true) and
    boolAliasDisj_valid(Set(false), true, []) == Set(false)

  run nestedNatBinderTest =
    allFirst_valid([[-1]]) == Set(true) and
    allFirst_valid([[1], [-1]]) == Set(true)

  run strictBoundOverflowTest =
    natLt_valid(MIN) == Set(true) and
    natLt_valid(0) == Set(true) and
    natLt_valid(1) == Set(false) and
    strictLo_valid(MAX, MAX) == Set(true) and
    strictLo_valid(MAX, MIN) == Set(true) and
    strictLo_valid(MAX - 1, MAX) == Set(false) and
    strictBoth_valid(MAX, MIN) == Set(true) and
    strictBoth_valid(MIN, MIN) == Set(true) and
    strictBoth_valid(MAX, MAX) == Set(true) and
    strictBoth_valid(MIN, MIN + 1) == Set(true) and
    strictBoth_valid(MIN, MIN + 2) == Set(false)

  run divLeftUntrustedTest =
    divLeftUntrusted_valid(0) == Set() and
    divLeftUntrusted_valid(2) == Set(0, 2)
`,
    { backends: ["typescript", "rust"] },
  );
  // Upper-only `i: nat, i < xs.length` emits clean `xs.indices()` with no redundant nat filter.
  assert.match(qnt, /pure def allPosNat\(xs: List\[int\]\): bool =\s+xs\.indices\(\)\.forall\(/);
  assert.match(qnt, /pure def allPosListAlias\(xs: List\[int\]\): bool =\s+xs\.indices\(\)\.forall\(/);
  // Immediately following total lower bound keeps `n.to(n)` instead of widening to `0.to(n)`.
  assert.match(qnt, /pure def exactNat_valid\(n: int\): Set\[int\] =\s+n\.to\(n\)\.filter\(/);
});

test("discarded tentative bounds do not leak interpretation parameters into _valid", t => {
  const { cwd, src } = fixture(
    t,
    String.raw`
export function threshold(): number {
  //@ ensures 1 <= \result && \result <= 3
  return 1;
}
export function low(x: number): number {
  //@ requires x >= threshold()
  //@ ensures \result === x
  return x;
}
export function bounded(x: number): number {
  //@ ensures low(x) <= \result
  //@ ensures \result === x
  return x;
}
`,
  );
  const res = emitQuint(loadTypedInfo(src, { bodies: true }), "item.ts");
  assert.deepEqual(res.diagnostics, []);
  assert.equal(res.emitted.parameters.bounded_valid, undefined);
  assert.match(res.code, /pure def bounded_valid\(x: int\): Set\[int\] =\s+Set\(x\)\.filter\(/);

  if (!hasQuint()) {
    t.skip("Quint unavailable");
    return;
  }
  writeFileSync(path.join(cwd, "item.contracts.qnt"), res.code);
  writeFileSync(
    path.join(cwd, "probe.qnt"),
    `module probe {
  import item_contracts.* from "./item.contracts"
  run noLeakTest = bounded_valid(5) == Set(5)
}
`,
  );
  execFileSync("quint", ["test", "probe.qnt", "--backend=typescript", "--seed=0x42"], {
    cwd,
    stdio: "pipe",
  });
});

// ── 6. Cross-backend truncating / and % ─────────────────────

test("signed integer / and % use truncating helpers matching LemmaScript across backends", t => {
  const { cwd, src } = fixture(
    t,
    String.raw`
export function truncDiv(a: bigint, b: bigint): bigint {
  //@ requires b !== 0n
  //@ ensures \result === a / b
  return a / b;
}

export function truncMod(a: number, b: number): number {
  //@ requires b !== 0
  //@ ensures \result === a % b
  return a % b;
}

export function truncBigMod(a: bigint, b: bigint): bigint {
  //@ requires b !== 0n
  //@ ensures \result === a % b
  return a % b;
}

export function guardedDiv(a: bigint, b: bigint): bigint {
  //@ ensures b !== 0n
  //@ ensures \result === a / b
  return a / b;
}

export function guardedMod(a: number, b: number): number {
  //@ ensures b !== 0
  //@ ensures \result === a % b
  return a % b;
}
`,
  );

  const qnt = emitQuintFile(loadTypedInfo(src, { bodies: true }), "item.ts");
  assert.match(qnt, /pure def __lsq_truncDiv\(/);
  assert.match(qnt, /pure def __lsq_truncMod\(/);

  // Real division (`number / number`) must remain rejected.
  assert.throws(() => {
    const { src: realSrc } = fixture(
      t,
      `export function divReal(a: number, b: number): number {\n  //@ requires b !== 0\n  //@ ensures \\result === a / b\n  return a / b;\n}\n`,
    );
    emitQuintFile(loadTypedInfo(realSrc, { bodies: true }), "real.ts");
  }, QuintEmitError);

  // Collision avoidance if user already defines `__lsq_truncDiv` / `__lsq_truncMod`.
  const { src: colSrc } = fixture(
    t,
    `export function __lsq_truncDiv(x: number): number {\n  //@ ensures \\result === x + 1\n  return x + 1;\n}\nexport function modUse(a: bigint, b: bigint): bigint {\n  //@ requires b !== 0n\n  //@ ensures \\result === a / b\n  return a / b;\n}\n`,
  );
  const colQnt = emitQuintFile(loadTypedInfo(colSrc, { bodies: true }), "col.ts");
  assert.match(colQnt, /pure def __lsq_truncDiv_\(/);

  if (!hasQuint()) {
    t.skip("Quint unavailable");
    return;
  }

  writeFileSync(path.join(cwd, "item.contracts.qnt"), qnt);
  const cases = `
  val AllSignsMatch =
    truncDiv(5, 2) == 2 and
    truncDiv(-5, 2) == -2 and
    truncDiv(5, -2) == -2 and
    truncDiv(-5, -2) == 2 and
    truncDiv(0, 2) == 0 and
    truncDiv(0, -2) == 0 and
    truncDiv(-4, 2) == -2 and
    truncDiv(4, -2) == -2 and
    truncMod(5, 2) == 1 and
    truncMod(-5, 2) == -1 and
    truncMod(5, -2) == 1 and
    truncMod(-5, -2) == -1 and
    truncMod(0, 2) == 0 and
    truncMod(0, -2) == 0 and
    truncMod(-4, 2) == 0 and
    truncMod(4, -2) == 0 and
    truncBigMod(-5, 2) == -1 and
    truncBigMod(5, -2) == 1 and
    truncBigMod(-5, -2) == -1
`;
  // Ensure backend availability filter never swallows real TLC or Apalache counterexamples.
  assert.equal(
    isBackendUnavailable(
      "[TLC] Running TLC model checker...\n[violation] Found an issue (120ms).\n",
      "Error: Invariant Inv is violated.",
    ),
    false,
  );
  assert.equal(
    isBackendUnavailable(
      "Output directory: _apalache-out\nThe outcome is: Counterexample\n[violation] Found an issue (400ms).\n",
      "error: found a counterexample",
    ),
    false,
  );
  assert.equal(isBackendUnavailable("", "Error: spawn EPERM\n  at apalache.js"), true);
  assert.equal(isBackendUnavailable("", "Failed to fetch from GitHub: Forbidden"), true);

  writeFileSync(
    path.join(cwd, "arith_probe.qnt"),
    `module arith_probe {
  import item_contracts.* from "./item.contracts"
  var done: bool
  var zeroDiv: int
  action init = all { done' = AllSignsMatch, zeroDiv' = 0 }
  action step = all { done' = (guardedDiv_valid(5, zeroDiv) == Set() and guardedMod_valid(5, zeroDiv) == Set()), zeroDiv' = zeroDiv }
  ${cases}
  val Inv = done and AllSignsMatch
  run allSignsTest = AllSignsMatch and guardedDiv_valid(5, 0) == Set() and guardedMod_valid(5, 0) == Set()
}
`,
  );

  // Separate i64::MIN (-2^63) boundary probe for TypeScript and Rust simulators
  // (TLC uses 32-bit integers for literals, so keep 64-bit MIN checks on TS + Rust).
  writeFileSync(
    path.join(cwd, "arith_min_probe.qnt"),
    `module arith_min_probe {
  import item_contracts.* from "./item.contracts"
  pure val MIN = -9223372036854775807 - 1
  run i64MinBoundaryTest =
    truncDiv(MIN, 2) == -4611686018427387904 and
    truncMod(MIN, 2) == 0 and
    truncDiv(2, MIN) == 0 and
    truncMod(2, MIN) == 2 and
    truncDiv(MIN, -2) == 4611686018427387904 and
    truncMod(MIN, -2) == 0 and
    truncDiv(MIN, 1) == MIN and
    truncMod(MIN, 1) == 0 and
    truncMod(MIN, -1) == 0 and
    truncDiv(MIN, MIN) == 1 and
    truncMod(MIN, MIN) == 0 and
    truncDiv(MIN, 3) == -3074457345618258602 and
    truncMod(MIN, 3) == -2 and
    truncDiv(-1, MIN) == 0 and
    truncMod(-1, MIN) == -1
}
`,
  );

  // TypeScript simulator
  execFileSync("quint", ["test", "arith_probe.qnt", "--backend=typescript"], { cwd, stdio: "pipe" });
  execFileSync("quint", ["test", "arith_min_probe.qnt", "--backend=typescript"], { cwd, stdio: "pipe" });

  // Rust simulator (when available)
  for (const probeFile of ["arith_probe.qnt", "arith_min_probe.qnt"]) {
    const rustRes = spawnSync("quint", ["test", probeFile, "--backend=rust"], {
      cwd,
      encoding: "utf8",
    });
    if (rustRes.status !== 0 && !isBackendUnavailable(rustRes.stdout, rustRes.stderr)) {
      assert.equal(rustRes.status, 0, `Rust backend failed on ${probeFile}:\n${rustRes.stdout}\n${rustRes.stderr}`);
    }
  }

  // TLC and Apalache (skip ONLY on explicit backend-unavailability errors, never counterexamples)
  for (const verifier of ["tlc", "apalache"] as const) {
    const vRes = spawnSync(
      "quint",
      ["verify", "arith_probe.qnt", `--backend=${verifier}`, "--invariant=Inv", "--max-steps=1"],
      { cwd, encoding: "utf8" },
    );
    if (vRes.status !== 0 && !isBackendUnavailable(vRes.stdout, vRes.stderr)) {
      assert.equal(vRes.status, 0, `quint verify --backend=${verifier} failed:\n${vRes.stdout}\n${vRes.stderr}`);
    }
  }
});

test("frozen --candidates universe preserves stable __lsq_truncMod across % and string-literal mutations", t => {
  if (!hasQuint()) {
    t.skip("Quint unavailable");
    return;
  }
  const root = mkdtempSync(path.join(tmpdir(), "lq-cand-mod-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  mkdirSync(path.join(root, "src"));
  mkdirSync(path.join(root, "specs"));
  const sourcePath = path.join(root, "src/rem.ts");
  const specPath = path.join(root, "specs/rem.qnt");

  writeFileSync(
    sourcePath,
    String.raw`
export interface RemPair {
  rem: number;
  ok: boolean;
}
export function makeRem(a: number): RemPair {
  //@ ensures \result.rem === a % 2
  //@ ensures \result.ok === true
  //@ ensures "__lsq_truncMod" !== ""
  return { rem: a % 2, ok: true };
}
`,
  );
  writeFileSync(
    specPath,
    `module rem {
  import rem_contracts.* from "../src/rem.contracts"
  var cur: RemPair
  action init = cur' = { rem: -1, ok: true }
  action step = {
    nondet c = makeRem_candidates(-5).oneOf()
    cur' = c
  }
  val Inv = cur.rem == -1 and cur.ok
}
`,
  );

  const report = mutateContracts({
    sourcePath,
    specPath,
    main: "rem",
    invariant: "Inv",
    candidates: ["makeRem"],
    maxSamples: 20,
    maxSteps: 5,
    seed: "0x42",
  });
  assert.equal(report.baselineOk, true, report.baselineError);
  assert.equal(report.summary.typecheckError, 0, JSON.stringify(report.results));
  assert.equal(report.summary.emitError, 0, JSON.stringify(report.results));
  assert.equal(report.summary.killed, 2, JSON.stringify(report.results));
  assert.equal(report.summary.survived, 1, JSON.stringify(report.results));
});

test("zero division in __lsq_truncDiv and __lsq_truncMod still raises runtime error instead of false mutation kill", t => {
  if (!hasQuint()) {
    t.skip("Quint unavailable");
    return;
  }
  const root = mkdtempSync(path.join(tmpdir(), "lq-div0-mut-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  mkdirSync(path.join(root, "src"));
  mkdirSync(path.join(root, "specs"));
  const sourcePath = path.join(root, "src/zero_div.ts");
  const specPath = path.join(root, "specs/zero_div.qnt");

  writeFileSync(
    sourcePath,
    String.raw`
export function zeroRem(n: number): boolean {
  //@ ensures \result === (n !== 0 && 0 % n === 0)
  return n !== 0 && 0 % n === 0;
}
export function zeroDiv(n: bigint): boolean {
  //@ ensures \result === (n !== 0n && 0n / n === 0n)
  return n !== 0n && 0n / n === 0n;
}
`,
  );
  writeFileSync(
    specPath,
    `module zero_div {
  import zero_div_contracts.* from "../src/zero_div.contracts"
  var ok: bool
  action init = ok' = false
  action step = {
    nondet r1 = zeroRem_valid(0).oneOf()
    nondet r2 = zeroDiv_valid(0).oneOf()
    ok' = r1 or r2
  }
  val Inv = not(ok)
}
`,
  );

  const report = mutateContracts({
    sourcePath,
    specPath,
    main: "zero_div",
    invariant: "Inv",
    maxSamples: 10,
    maxSteps: 3,
    seed: "0x42",
  });
  assert.equal(report.baselineOk, true, report.baselineError);
  const dropRemNonZero = report.results.find(r => r.fn === "zeroRem" && r.subClauseIndex === 0);
  const dropDivNonZero = report.results.find(r => r.fn === "zeroDiv" && r.subClauseIndex === 0);
  assert.ok(dropRemNonZero, `missing zeroRem[0.0]: ${JSON.stringify(report.results)}`);
  assert.ok(dropDivNonZero, `missing zeroDiv[0.0]: ${JSON.stringify(report.results)}`);
  assert.equal(dropRemNonZero.status, "runtime-error", `0 % 0 must fail as runtime-error, not ${dropRemNonZero.status}`);
  assert.equal(dropDivNonZero.status, "runtime-error", `0 / 0 must fail as runtime-error, not ${dropDivNonZero.status}`);
});

test("wf deduplication and .indices() bounds tracking keep guards minimal without losing soundness", t => {
  const qnt = runQuintCheck(
    t,
    String.raw`
export interface Pair {
  a: number;
  b: number;
  c: number;
  d: number;
}

export interface Node {
  edges: number[];
}

// 1. Self-indexing inside res.indices() omits tautological 0 <= i && i < res.length.
export function allPos(xs: number[]): number[] {
  //@ ensures forall(i, 0 <= i && i < \result.length ==> \result[i] > 0)
  return xs;
}

// 2. Multi-field && chain + identical-guard conditional inside xs.indices()
//    checks 0 <= i && i < res.length ONCE instead of quadratically, while
//    still guarding res[i] (different array from xs) and rejecting short res.
export function copyPairs(xs: Pair[], flag: boolean): Pair[] {
  //@ ensures \result.length === xs.length
  //@ ensures forall(i, 0 <= i && i < xs.length ==> \result[i].a === xs[i].a && \result[i].b === xs[i].b && \result[i].c === xs[i].c && \result[i].d === xs[i].d)
  //@ ensures forall(i, 0 <= i && i < xs.length ==> (flag ? \result[i].a === 1 : \result[i].a === xs[i].a))
  return xs;
}

// 3. Explicit bounds antecedent (0 <= k && k < res.length ==> res[k] > 0) does not emit P implies P.
export function guardedAt(k: number): number[] {
  //@ ensures 0 <= k && k < \result.length ==> \result[k] > 0
  return [];
}

// 4. Nested .indices() omits tautological bounds on res[i] and res[i].edges[j],
//    while still guarding res[res[i].edges[j]] and rejecting OOB targets.
export function closedGraph(g: Node[]): Node[] {
  //@ ensures forall(i, 0 <= i && i < \result.length ==> forall(j, 0 <= j && j < \result[i].edges.length ==> 0 <= \result[i].edges[j] && \result[i].edges[j] < i && \result[\result[i].edges[j]].edges.length >= 0))
  return g;
}

// 5. Alpha-hygiene: inner binder i ranging over ys.indices() must NOT suppress
//    the bounds guard on res[i] even though an outer binder i ranged over res.indices().
export function shadowedIndices(xs: number[], ys: number[]): number[] {
  //@ ensures forall(i, 0 <= i && i < \result.length ==> forall(i, 0 <= i && i < ys.length ==> \result[i] > 0))
  return xs;
}

// 5b. Same shadowing check under control-dependent _valid oracle.
export function shadowedControl(xs: number[], ys: number[]): boolean {
  //@ ensures \result ==> forall(i, 0 <= i && i < xs.length ==> forall(i, 0 <= i && i < ys.length ==> xs[i] > 0))
  return false;
}

// 6. Offset index res[i + 1] inside res.indices() must STILL be guarded.
export function adjacentMatch(xs: number[]): number[] {
  //@ ensures forall(i, 0 <= i && i < \result.length ==> \result[i] === \result[i + 1])
  return xs;
}
`,
    `
  run cleanupSoundnessTest =
    // Short res fails cleanly (false, no crash)
    not(copyPairs_ensures([{ a: 1, b: 2, c: 3, d: 4 }], true, [])) and
    copyPairs_ensures([{ a: 1, b: 2, c: 3, d: 4 }], true, [{ a: 1, b: 2, c: 3, d: 4 }]) and
    // guardedAt handles out-of-bounds k cleanly
    guardedAt_ensures(5, []) and
    not(guardedAt_ensures(0, [0])) and
    // closedGraph rejects OOB edge target cleanly (false, no crash)
    closedGraph_ensures([{ edges: [] }, { edges: [0] }], [{ edges: [] }, { edges: [0] }]) and
    not(closedGraph_ensures([{ edges: [] }], [{ edges: [5] }])) and
    // shadowedIndices & shadowedControl reject OOB inner index on shorter array without crashing!
    not(shadowedIndices_ensures([1], [10, 20], [1])) and
    shadowedIndices_ensures([1, 2], [10, 20], [1, 2]) and
    shadowedControl_valid([1], [10, 20]) == Set(false) and
    shadowedControl_valid([1, 2], [10, 20]) == Set(true, false) and
    // adjacentMatch rejects non-empty list without crashing on res[i + 1]
    adjacentMatch_ensures([], []) and
    not(adjacentMatch_ensures([1], [1]))
`,
    { backends: ["typescript", "rust"] },
  );

  // 1. allPos_ensures has NO tautological `((0 <= i) and (i < res.length()))`.
  const allPosDef = qnt.match(/pure def allPos_ensures[\s\S]*?(?=\n\n  pure def )/)?.[0] ?? "";
  assert.doesNotMatch(allPosDef, /i < res\.length\(\)/);

  // 2. copyPairs_ensures checks `i < res.length()` ONCE per quantifier clause (no quadratic `implies`, no `if ... else ...` guard).
  const copyPairsDef = qnt.match(/pure def copyPairs_ensures[\s\S]*?(?=\n\n  pure def )/)?.[0] ?? "";
  assert.doesNotMatch(copyPairsDef, /i < xs\.length\(\)/);
  assert.equal((copyPairsDef.match(/i < res\.length\(\)/g) ?? []).length, 2, copyPairsDef);
  assert.doesNotMatch(copyPairsDef, /implies \(\(0 <= i\)/);

  // 3. guardedAt_ensures emits no tautological `implies ((0 <= k) and (k < res.length()))`.
  const guardedAtDef = qnt.match(/pure def guardedAt_ensures[\s\S]*?(?=\n\n  pure def )/)?.[0] ?? "";
  assert.doesNotMatch(guardedAtDef, /implies \(\(0 <= k\)/);

  // 4. closedGraph_ensures guards only `res[i].edges[j] < res.length()` (not `i < res.length()` or `j < res[i].edges.length()`).
  const closedGraphDef = qnt.match(/pure def closedGraph_ensures[\s\S]*?(?=\n\n  pure def )/)?.[0] ?? "";
  assert.doesNotMatch(closedGraphDef, /i < res\.length\(\)/);
  assert.doesNotMatch(closedGraphDef, /j < res\[i\]\.edges\.length\(\)/);
  assert.match(closedGraphDef, /res\[i\]\.edges\[j\] < res\.length\(\)/);

  // 5. shadowedIndices_ensures and shadowedControl_ensures STILL guard the inner shadowed binder.
  const shadowedDef = qnt.match(/pure def shadowedIndices_ensures[\s\S]*?(?=\n\n  pure def )/)?.[0] ?? "";
  assert.match(shadowedDef, /\(0 <= i_\w*\) and \(i_\w* < res\.length\(\)\)/);
  const shadowedCtrlDef = qnt.match(/pure def shadowedControl_ensures[\s\S]*?(?=\n\n  \/\/ Nondeterministic oracle)/)?.[0] ?? "";
  assert.match(shadowedCtrlDef, /\(0 <= i_\w*\) and \(i_\w* < xs\.length\(\)\)/);

  // 6. adjacentMatch_ensures STILL guards `res[i + 1]`.
  const adjDef = qnt.match(/pure def adjacentMatch_ensures[\s\S]*?(?=\n\})/)?.[0] ?? "";
  assert.match(adjDef, /\(i \+ 1\) < res\.length\(\)/);
});

test("nested array, map, and record aliases preserve bounds/key guards and method lowering", t => {
  runQuintCheck(
    t,
    String.raw`
export type Row = number[];
export type Matrix = Row[];
//@ type nat[]
export type NatRow = number[];
//@ type NatRow[]
export type NatMatrix = NatRow[];
export type Dict = Map<number, Row>;
export type Dicts = Dict[];

export function safeMatrix(xs: Matrix[]): boolean {
  //@ ensures \result ==> forall(m: Matrix, xs.includes(m) ==> m[0][0] > 0)
  return false;
}

export function safeNatMatrix(xs: NatMatrix[]): boolean {
  //@ ensures \result ==> forall(m: NatMatrix, xs.includes(m) ==> m[0].length > 0 && m[0][0] >= 0)
  return false;
}

export function safeMatrixNested(xs: Matrix[]): boolean {
  //@ ensures \result ==> forall(m: Matrix, xs.includes(m) ==> forall(r: Row, m.includes(r) ==> r[0] > 0))
  return false;
}

export function safeDicts(xs: Dicts[], k: number): boolean {
  //@ ensures \result ==> forall(ds: Dicts, xs.includes(ds) ==> ds[0].has(k) && ds[0].get(k)[0] > 0)
  return false;
}
`,
    `
  run nestedAliasGuardsTest =
    // [[[]]] has m = [[]], m[0] = [] — must NOT crash with QNT510 on either backend!
    safeMatrix_valid([[[]]]) == Set(false) and
    safeMatrix_valid([[]]) == Set(false) and
    safeMatrix_valid([[[5]]]) == Set(true, false) and
    safeMatrix_valid([[[-1]]]) == Set(false) and
    // NatMatrix: m[0].length lowers cleanly and negative nested elements are filtered by nat invariant
    safeNatMatrix_valid([[[]]]) == Set(false) and
    safeNatMatrix_valid([[[-1]]]) == Set(true, false) and
    safeNatMatrix_valid([[[0]]]) == Set(true, false) and
    // Nested Matrix -> Row alias quantifier also preserves bounds on r[0]
    safeMatrixNested_valid([[[]]]) == Set(false) and
    safeMatrixNested_valid([[[5]]]) == Set(true, false) and
    // Nested Map alias inside Array alias: .has, .get, and [0] all lower and guard cleanly
    safeDicts_valid([[Map(1 -> [])]], 1) == Set(false) and
    safeDicts_valid([[Map()]], 1) == Set(false) and
    safeDicts_valid([[Map(1 -> [7])]], 1) == Set(true, false)
`,
    { backends: ["typescript", "rust"] },
  );
});

test("shifted nat and int bounds avoid i64 overflow across extreme MIN/MAX combinations", t => {
  runQuintCheck(
    t,
    String.raw`
export function natShiftLt(k: number, n: number): boolean {
  //@ ensures \result === forall(i: nat, i + k < n ==> false)
  return false;
}
export function natShiftLe(k: number, n: number): boolean {
  //@ ensures \result === forall(i: nat, i + k <= n ==> false)
  return false;
}
export function natShiftLit1(n: number): boolean {
  //@ ensures \result === forall(i: nat, i + 1 < n ==> false)
  return false;
}
export function natShiftLitNeg1(n: number): boolean {
  //@ ensures \result === forall(i: nat, i + (-1) < n ==> false)
  return false;
}
export function natShiftLitNeg2(n: number): boolean {
  //@ ensures \result === forall(i: nat, i + (-2) < n ==> false)
  return false;
}
export function intShiftLeLt(lo: number, k: number, n: number): boolean {
  //@ ensures \result === forall(i, lo <= i && i + k < n ==> false)
  return false;
}
export function intShiftLeLe(lo: number, k: number, n: number): boolean {
  //@ ensures \result === forall(i, lo <= i && i + k <= n ==> false)
  return false;
}
export function intShiftLtLt(lo: number, k: number, n: number): boolean {
  //@ ensures \result === forall(i, lo < i && i + k < n ==> false)
  return false;
}
export function intShiftLtLe(lo: number, k: number, n: number): boolean {
  //@ ensures \result === forall(i, lo < i && i + k <= n ==> false)
  return false;
}
export function natShiftCompound(xs: number[], ys: number[]): boolean {
  //@ ensures \result ==> (xs.length > 0 && ys.length > 0 && forall(i: nat, i + xs[0] < ys[0] ==> false))
  return false;
}
`,
    `
  pure val MIN = -9223372036854775807 - 1
  pure val MAX = 9223372036854775807

  run shiftedBoundsTest =
    // Reviewer counterexample: n = MIN, k = 1 must not overflow in Rust!
    natShiftLt_valid(1, MIN) == Set(true) and
    natShiftLe_valid(1, MIN) == Set(true) and
    natShiftLit1_valid(MIN) == Set(true) and
    natShiftLit1_valid(0) == Set(true) and
    natShiftLit1_valid(1) == Set(true) and
    natShiftLit1_valid(2) == Set(false) and
    natShiftLitNeg1_valid(MIN) == Set(true) and
    natShiftLitNeg1_valid(-1) == Set(true) and
    natShiftLitNeg1_valid(0) == Set(false) and
    natShiftLitNeg2_valid(MIN) == Set(true) and
    natShiftLitNeg2_valid(-2) == Set(true) and
    natShiftLitNeg2_valid(-1) == Set(false) and
    natShiftLitNeg2_valid(0) == Set(false) and
    // Extreme nat shifted bounds (empty and singleton domains)
    natShiftLt_valid(MAX, MIN) == Set(true) and
    natShiftLe_valid(MAX, MIN) == Set(true) and
    natShiftLt_valid(MAX, 0) == Set(true) and
    natShiftLe_valid(MAX, 0) == Set(true) and
    natShiftLt_valid(MAX, MAX) == Set(true) and
    natShiftLe_valid(MAX, MAX) == Set(false) and
    natShiftLt_valid(0, MIN) == Set(true) and
    natShiftLe_valid(0, MIN) == Set(true) and
    natShiftLt_valid(-1, MIN) == Set(true) and
    natShiftLe_valid(-1, MIN) == Set(true) and
    natShiftLt_valid(MIN, MIN) == Set(true) and
    natShiftLe_valid(MIN, MIN) == Set(false) and
    // Extreme int shifted bounds across all 4 strictness combinations
    intShiftLeLt_valid(MIN, 1, MIN) == Set(true) and
    intShiftLeLe_valid(MIN, 1, MIN) == Set(true) and
    intShiftLeLt_valid(MIN, 1, MIN + 1) == Set(true) and
    intShiftLeLe_valid(MIN, 1, MIN + 1) == Set(false) and
    intShiftLeLt_valid(MIN, 1, MIN + 2) == Set(false) and
    intShiftLeLe_valid(MIN, MAX, -1) == Set(false) and
    intShiftLeLt_valid(MIN, MAX, -1) == Set(true) and
    intShiftLtLe_valid(MIN, MAX, -1) == Set(true) and
    intShiftLeLt_valid(MIN, MAX, 0) == Set(false) and
    intShiftLeLe_valid(MIN, MAX, MIN) == Set(true) and
    intShiftLeLt_valid(MAX, -1, MAX) == Set(false) and
    intShiftLtLt_valid(MAX, -1, MAX) == Set(true) and
    intShiftLtLt_valid(MAX - 1, -1, MAX) == Set(false) and
    intShiftLeLt_valid(MAX, MIN, 0) == Set(false) and
    intShiftLtLt_valid(MAX, MIN, 0) == Set(true) and
    intShiftLeLt_valid(MAX, 0, MAX) == Set(true) and
    intShiftLtLe_valid(MAX, 0, MAX) == Set(true) and
    intShiftLtLt_valid(MAX, 0, MAX) == Set(true) and
    intShiftLeLe_valid(MAX, 0, MAX) == Set(false) and
    // Compound non-atomic shifted endpoints (bound via val _hi / _off)
    natShiftCompound_valid([1], [MIN]) == Set(true, false) and
    natShiftCompound_valid([1], [2]) == Set(false) and
    natShiftCompound_valid([], []) == Set(false) and
    // Exhaustive grid of empty/small shifted int & nat cases (200+ combinations)
    Set(MIN, MIN + 1, -2, -1, 0, 1, 2, MAX - 1, MAX).forall(n =>
      Set(1, 2, MAX).forall(k =>
        (n <= 0 implies (natShiftLt(k, n) and natShiftLe(k, n))) and
        (n <= MIN + 1 implies (intShiftLeLt(MIN, k, n) and intShiftLtLt(MIN, k, n) and intShiftLtLe(MIN, k, n)))
      )
    ) and
    Set(-3, -2, -1, 0, 1, 2, 3).forall(lo =>
      Set(-2, -1, 0, 1, 2).forall(k =>
        Set(-3, -2, -1, 0, 1, 2, 3).forall(n =>
          (intShiftLeLt(lo, k, n) == (lo + k >= n)) and
          (intShiftLeLe(lo, k, n) == (lo + k > n)) and
          (intShiftLtLt(lo, k, n) == (lo + 1 + k >= n)) and
          (intShiftLtLe(lo, k, n) == (lo + 1 + k > n))
        )
      )
    )
`,
    { backends: ["typescript", "rust"] },
  );
});

test("guard deduplication stays fast on 200-conjunct contracts", t => {
  const distinct = Array.from({ length: 200 }, (_, i) => `xs[${i}] > ${i}`).join(" && ");
  const repeated = Array.from({ length: 200 }, (_, i) => `\\result[0] > ${i}`).join(" && ");
  const { src } = fixture(
    t,
    `export function distinct200(xs: number[]): boolean {\n  //@ ensures \\result ==> (${distinct})\n  return false;\n}\nexport function repeated200(xs: number[]): number[] {\n  //@ ensures \\result.length >= 0 ==> (${repeated})\n  return xs;\n}\n`,
  );
  const info = loadTypedInfo(src, { bodies: true });
  const t0 = performance.now();
  const qnt = emitQuintFile(info, "item.ts");
  const elapsedMs = performance.now() - t0;
  assert.ok(elapsedMs < 1500, `200-conjunct emission took ${elapsedMs.toFixed(1)}ms (expected <1500ms)`);
  const repDef = qnt.match(/pure def repeated200_ensures[\s\S]*?(?=\n\})/)?.[0] ?? "";
  assert.equal((repDef.match(/0 < res\.length\(\)/g) ?? []).length, 1, "repeated200 should check bounds once");
});

test("record --candidates resolves primitive alias fields without emitting string fallbacks", t => {
  const qnt = runQuintCheck(
    t,
    String.raw`
//@ type nat
export type NatId = number;
export type Flag = boolean;
export interface Entry {
  id: NatId;
  active: Flag;
}

export function bumpEntry(e: Entry): Entry {
  //@ ensures \result.id === e.id + 1
  //@ ensures \result.active === !e.active
  return { id: e.id + 1, active: !e.active };
}
`,
    `
  run primAliasRecordCandidatesTest =
    bumpEntry_candidates({ id: 0, active: false }) == Set({ id: 1, active: true }) and
    bumpEntry_candidates({ id: 2, active: true }) == Set({ id: 3, active: false })
`,
    { backends: ["typescript", "rust"], emitOpts: { candidates: ["bumpEntry"] } },
  );
  assert.doesNotMatch(qnt, /__other__/);
});

test("intrinsic nat zero stays a fallback behind later safe singletons and bounds", t => {
  const qnt = runQuintCheck(
    t,
    String.raw`
export function hasZeroUnderShift(k: number, n: number): boolean {
  //@ ensures \result === exists(i: nat, i + k <= n && i === 0)
  return k <= n;
}

export function emptySearch(n: number, k: number): boolean {
  //@ requires n <= 0
  //@ ensures \result === exists(i: nat, i < n && (i === k * k || i === 1) && 0 <= i)
  return false;
}

export function onlyZero(n: bigint, k: bigint): bigint {
  //@ type \result nat
  //@ ensures \result < 1n && (\result === 0n || (n <= \result && \result + k <= n)) && 0n <= \result
  return 0n;
}

export function natUpperThenPartial(xs: number[], n: number): boolean {
  //@ ensures \result ==> forall(i: nat, i < n && xs[i] > 0 && i === 0 ==> xs[i] < 10)
  return false;
}
`,
    `
  run natFallbackSingletonTest = {
    val maxI64 = 9223372036854775807
    and(
      hasZeroUnderShift_valid(-1, maxI64) == Set(true),
      hasZeroUnderShift_valid(0, 200000) == Set(true),
      hasZeroUnderShift_valid(5, 3) == Set(false),
      emptySearch_valid(0, 4000000000) == Set(false),
      emptySearch_valid(200000, 3) == Set(true),
      onlyZero_valid(maxI64, -1) == Set(0),
      natUpperThenPartial_valid([], 0) == Set(false, true),
      natUpperThenPartial_valid([5], 1) == Set(false, true),
      natUpperThenPartial_valid([20], 1) == Set(false)
    )
  }
`,
    { backends: ["typescript", "rust"] },
  );
  const shiftFn = qnt.match(/pure def hasZeroUnderShift_ensures[\s\S]*?(?=\n\n)/)?.[0] ?? "";
  assert.match(shiftFn, /Set\(0\)/, "exists(i: nat, i + k <= n && i === 0) should enumerate Set(0)");
  assert.doesNotMatch(shiftFn, /\.to\(/, "should not prematurely commit to 0.to(n - k)");
});

test("capped ranges refine to later exact values, membership, indices, and tight disjunctions without Rust overflow", t => {
  const qnt = runQuintCheck(
    t,
    String.raw`
export function cappedSum(a: number, b: number): number {
  //@ ensures 0 <= \result && \result <= 1000000
  //@ ensures \result === a + b
  return a + b;
}

export function cappedNatSum(a: number, b: number): number {
  //@ type \result nat
  //@ ensures \result <= 4294967295
  //@ ensures \result === a + b
  return a + b;
}

export function cappedDisj(xs: number[]): number {
  //@ ensures -1 <= \result && \result <= 1000000
  //@ ensures \result === -1 || (0 <= \result && \result < xs.length)
  return -1;
}

export function cappedIndices(xs: number[]): number {
  //@ ensures 0 <= \result && \result <= 1000000
  //@ ensures \result < xs.length
  return 0;
}

export function natCapMembership(n: number, s: ReadonlySet<number>): boolean {
  //@ ensures \result === forall(i: nat, i <= n && s.has(i) ==> i >= 0)
  return true;
}

export function symbolicRangeSum(lo: number, hi: number, a: number, b: number): number {
  //@ ensures lo <= \result && \result <= hi
  //@ ensures \result === a + b
  return a + b;
}

export function strictSymbolicRangeSum(lo: number, hi: number, a: number, b: number): number {
  //@ ensures lo < \result && \result < hi
  //@ ensures \result === a + b
  return a + b;
}

export function natNegLoEmptySquare(m: number, n: number, k: number): boolean {
  //@ ensures \result === exists(i: nat, m <= i && i <= n && i === k * k)
  return false;
}
`,
    `
  pure val MAX = 9223372036854775807

  run cappedRangeRefinementTest =
    cappedSum_valid(3, 4) == Set(7) and
    cappedSum_valid(-1, 0) == Set() and
    cappedNatSum_valid(10, 20) == Set(30) and
    cappedNatSum_valid(-5, 1) == Set() and
    cappedDisj_valid([10, 20]) == Set(-1, 0, 1) and
    cappedDisj_valid([]) == Set(-1) and
    cappedIndices_valid([10, 20]) == Set(0, 1) and
    cappedIndices_valid([]) == Set() and
    natCapMembership_valid(200000, Set(-5, 1, 2)) == Set(true) and
    // Empty symbolic ranges must guard arithmetic refinements against Rust overflow.
    symbolicRangeSum_valid(10, 5, MAX, 1) == Set() and
    symbolicRangeSum_valid(0, 1000000, 3, 4) == Set(7) and
    strictSymbolicRangeSum_valid(MAX, MAX, MAX, 1) == Set() and
    strictSymbolicRangeSum_valid(0, 1, MAX, 1) == Set() and
    strictSymbolicRangeSum_valid(0, 2, 1, 0) == Set(1) and
    natNegLoEmptySquare_valid(-5, -1, 4000000000) == Set(false) and
    natNegLoEmptySquare_valid(-5, 10, 3) == Set(true)
`,
    { backends: ["typescript", "rust"] },
  );

  for (const name of ["cappedSum_valid", "cappedNatSum_valid", "cappedDisj_valid", "cappedIndices_valid"]) {
    const def = qnt.match(new RegExp(`pure def ${name}[\\s\\S]*?(?=\\n\\n|\\n\\})`))?.[0] ?? "";
    assert.ok(def.length > 0, `missing ${name}`);
    assert.doesNotMatch(def, /\.to\(/, `${name} should not widen to an integer range:\n${def}`);
  }
  const cappedSumDef = qnt.match(/pure def cappedSum_valid[\s\S]*?(?=\n\n)/)?.[0] ?? "";
  assert.match(cappedSumDef, /Set\(\(a \+ b\)\)\.filter\(/, cappedSumDef);
  const cappedNatDef = qnt.match(/pure def cappedNatSum_valid[\s\S]*?(?=\n\n)/)?.[0] ?? "";
  assert.match(cappedNatDef, /Set\(\(a \+ b\)\)\.filter\(/, cappedNatDef);
  const cappedDisjDef = qnt.match(/pure def cappedDisj_valid[\s\S]*?(?=\n\n)/)?.[0] ?? "";
  assert.match(cappedDisjDef, /Set\(\(-1\)\)\.union\(xs\.indices\(\)\)/, cappedDisjDef);
  const natMemDef = qnt.match(/pure def natCapMembership_ensures[\s\S]*?(?=\n\n)/)?.[0] ?? "";
  assert.doesNotMatch(natMemDef, /\.to\(/, natMemDef);
});

test("unconditional first-clause _valid domains do not mask precondition violations or leak model params", t => {
  const { cwd, src } = fixture(
    t,
    String.raw`
export function threshold(): number {
  //@ ensures 1 <= \result && \result <= 3
  return 1;
}
export function low(x: number): number {
  //@ requires x >= threshold()
  //@ ensures \result === x
  return x;
}
export function wrapLow(x: number): number {
  //@ requires x >= threshold()
  //@ ensures \result === low(x)
  return low(x);
}
export function firstOf(xs: number[]): number {
  //@ requires xs.length > 0
  //@ ensures \result === xs[0]
  return xs[0];
}
export function divExact(a: bigint, b: bigint): bigint {
  //@ requires b !== 0n
  //@ ensures \result === a / b
  return a / b;
}
`,
  );

  const res = emitQuint(loadTypedInfo(src, { bodies: true }), "item.ts");
  assert.deepEqual(res.diagnostics, []);
  // Unconditional clause-0 call must not leak `model_threshold` into `wrapLow_valid`.
  assert.equal(res.emitted.parameters.wrapLow_ensures, undefined);
  assert.equal(res.emitted.parameters.wrapLow_valid, undefined);
  assert.match(res.code, /pure def firstOf_valid\(xs: List\[int\]\): Set\[int\] =\s+Set\(xs\[0\]\)\.filter\(/);

  if (!hasQuint()) {
    t.skip("Quint unavailable");
    return;
  }

  writeFileSync(path.join(cwd, "item.contracts.qnt"), res.code);
  writeFileSync(
    path.join(cwd, "ok_probe.qnt"),
    `module ok_probe {
  import item_contracts.* from "./item.contracts"
  run okTest =
    firstOf_valid([7]) == Set(7) and
    wrapLow_valid(5) == Set(5) and
    divExact_valid(-5, 2) == Set(-2)
}
`,
  );
  execFileSync("quint", ["test", "ok_probe.qnt", "--backend=typescript", "--seed=0x42"], {
    cwd,
    stdio: "pipe",
  });

  // Calling firstOf_valid([]) or divExact_valid(5, 0) violates requires and must error rather than returning Set().
  for (const [probeName, expr] of [
    ["oob_probe.qnt", "firstOf_valid([]) == Set()"],
    ["div0_probe.qnt", "divExact_valid(5, 0) == Set()"],
  ] as const) {
    writeFileSync(
      path.join(cwd, probeName),
      `module probe {\n  import item_contracts.* from "./item.contracts"\n  run badCallTest = ${expr}\n}\n`,
    );
    for (const backend of ["typescript", "rust"] as const) {
      const r = spawnSync("quint", ["test", probeName, `--backend=${backend}`, "--seed=0x42"], {
        cwd,
        encoding: "utf8",
      });
      if (backend === "rust" && r.status !== 0 && isBackendUnavailable(r.stdout, r.stderr)) {
        continue;
      }
      assert.notEqual(
        r.status,
        0,
        `${probeName} (${backend}) should raise a runtime error on precondition violation instead of returning Set()`,
      );
    }
  }
});

test("range replacement preserves skipped arithmetic and does not overflow shifted guards", t => {
  const qnt = runQuintCheck(
    t,
    String.raw`
export function shortOr(k: number): boolean {
  //@ ensures \result === exists(i, 0 <= i && i <= 0 && (i === 0 || i === k * k))
  return true;
}
export function shortAnd(k: number): boolean {
  //@ ensures \result === exists(i, 0 <= i && i <= 0 && i > 0 && i === k * k)
  return false;
}
export function shortIndices(k: number, xs: number[]): boolean {
  //@ ensures \result === exists(i: nat, 0 <= i && i < 0 && i < xs.length && i === k * k)
  return false;
}
export function shortResult(k: number): number {
  //@ ensures 0 <= \result && \result <= 0
  //@ ensures \result === 0 || \result === k * k
  return 0;
}
export function shiftedResult(k: bigint): bigint {
  //@ ensures 0n <= \result && \result + 1n <= 1n
  //@ ensures \result === 0n || \result === k
  return 0n;
}
export function shiftedPoint(k: number, n: number, j: number): boolean {
  //@ ensures \result === exists(i: nat, i + k <= n && i === j)
  return j >= 0 && j + k <= n;
}
export function lastIndex(n: number): boolean {
  //@ ensures \result === exists(i: nat, i < n && i === n - 1)
  return n > 0;
}
export function helperPlus(x: number): number {
  //@ ensures \result === x + 1
  return x + 1;
}
export function cappedHelper(x: number): number {
  //@ ensures 0 <= \result && \result <= 1000000
  //@ ensures \result === helperPlus(x)
  return helperPlus(x);
}
export function cappedMod(a: number, b: number): number {
  //@ ensures 0 <= \result && \result <= 1000000
  //@ ensures \result === a % b
  return a % b;
}
export function cappedIndex(xs: number[]): number {
  //@ ensures 0 <= \result && \result <= 1000000
  //@ ensures \result === xs[0]
  return xs[0];
}
export function cappedNatMod(a: number, b: number): number {
  //@ type \result nat
  //@ ensures \result <= 4294967295
  //@ ensures \result === a % b
  return a % b;
}
export function symbolicRangeMod(lo: number, hi: number, a: number, b: number): number {
  //@ ensures lo <= \result && \result <= hi
  //@ ensures \result === a % b
  return a % b;
}
`,
    `
  run refinementOrderTest = and(
    shortOr_valid(4000000000) == Set(true),
    shortAnd_valid(4000000000) == Set(false),
    shortIndices_valid(4000000000, [1]) == Set(false),
    shortResult_valid(4000000000) == Set(0),
    shiftedResult_valid(9223372036854775807) == Set(0),
    shiftedPoint_valid(-1, 9223372036854775807, 0) == Set(true),
    shiftedPoint_valid(1, 1, 9223372036854775807) == Set(false),
    lastIndex_valid(100000) == Set(true),
    lastIndex_valid(-9223372036854775807 - 1) == Set(false),
    cappedHelper_valid(4) == Set(5),
    cappedHelper_valid(-5) == Set(),
    cappedMod_valid(5, 2) == Set(1),
    cappedMod_valid(5, 0) == Set(),
    cappedMod_valid(-5, 2) == Set(),
    cappedIndex_valid([42]) == Set(42),
    cappedIndex_valid([]) == Set(),
    cappedNatMod_valid(5, 2) == Set(1),
    cappedNatMod_valid(5, 0) == Set(),
    symbolicRangeMod_valid(10, 5, 5, 0) == Set(),
    symbolicRangeMod_valid(0, 1000000, 5, 0) == Set(),
    symbolicRangeMod_valid(0, 1000000, 5, 2) == Set(1)
  )
`,
    { backends: ["typescript", "rust"] },
  );
  for (const name of ["cappedHelper_valid", "cappedMod_valid", "cappedIndex_valid", "cappedNatMod_valid", "symbolicRangeMod_valid"]) {
    const def = qnt.match(new RegExp(`pure def ${name}[\\s\\S]*?(?=\\n\\n|\\n\\})`))?.[0] ?? "";
    assert.ok(def.length > 0, `missing ${name}`);
    assert.doesNotMatch(def, /\.to\(/, `${name} should not widen to an integer range:\n${def}`);
  }
});

// ── 7. Three-stage reference vs optimized differential tests ─

test("reference translation (optimizeDomains: false) and Stage 2 optimizations agree on acceptance and small-input semantics", t => {
  // 1. Discarded tentative bounds are never lowered before Stage 3.
  const binders = new BinderFactory();
  const loweredNodes: TExpr[] = [];
  const xVar: TExpr = { kind: "var", name: "x", ty: { kind: "int" } };
  const badLo: TExpr = { kind: "var", name: "tentativeLo", ty: { kind: "int" } };
  const resVar: TExpr = { kind: "var", name: "\\result", ty: { kind: "int" } };
  const mentionsVar = (e: TExpr, v: string): boolean =>
    e.kind === "var" ? e.name === v
      : e.kind === "binop" ? mentionsVar(e.left as TExpr, v) || mentionsVar(e.right as TExpr, v)
        : false;
  const mockOps: EnumerationOps = {
    lower: (e: TExpr) => {
      loweredNodes.push(e);
      return loweredAtom(qGlobal(String(e.name)));
    },
    mentionsVar,
    binders,
  };
  const discDom = planResultDomain(
    { kind: "int" },
    [
      { kind: "binop", op: "<=", left: badLo, right: resVar, ty: { kind: "bool" } },
      { kind: "binop", op: "===", left: resVar, right: xVar, ty: { kind: "bool" } },
    ],
    mockOps,
  );
  assert.ok(discDom);
  assert.equal(loweredNodes.filter(n => n === badLo).length, 0, "discarded bound must never be lowered");
  assert.equal(loweredNodes.filter(n => n === xVar).length, 1);

  // 2. Acceptance parity on unsafe quantifiers and unsupported expressions.
  const rejectedCases = [
    `export function bad(xs: number[]): boolean {\n  //@ ensures \\result ==> forall(i, xs[i] > 0 && 0 <= i && i < xs.length ==> xs[i] < 10)\n  return false;\n}\n`,
    `export function bad(xs: number[]): boolean {\n  //@ ensures \\result ==> forall(i, (xs.length > 0 && i === xs[0]) || i === 5 ==> i >= 0)\n  return false;\n}\n`,
    `export function bad(): boolean {\n  //@ ensures \\result === exists(i, 0 <= i && i < 0 && i === 1.5)\n  return false;\n}\n`,
  ];
  for (const srcText of rejectedCases) {
    const { src } = fixture(t, srcText);
    const typed = loadTypedInfo(src, { bodies: true });
    const refRes = emitQuintWithMetadata(typed, "item.ts", { optimizeDomains: false });
    const optRes = emitQuintWithMetadata(typed, "item.ts", { optimizeDomains: true });
    assert.ok(refRes.diagnostics.some(d => d.severity === "error"), srcText);
    assert.deepEqual(
      refRes.diagnostics.map(d => ({ severity: d.severity, fn: d.fn })),
      optRes.diagnostics.map(d => ({ severity: d.severity, fn: d.fn })),
    );
    assert.deepEqual(refRes.emitted.oracles, optRes.emitted.oracles);
  }

  // 3. Small-input semantic equivalence across every Stage 2 optimization (O1-O5) on TS + Rust.
  const diffSrc = String.raw`
export function afterUnion(): boolean {
  //@ ensures \result === exists(i, (i === 0 || i === 1) && i > 1)
  return false;
}
export function beforeUnion(): boolean {
  //@ ensures \result === forall(i, i > 0 && (i === 0 || i === 1) ==> i > 0)
  return true;
}
export function narrowedUnion(n: number): boolean {
  //@ ensures \result === exists(i: nat, ((i <= n && n <= i) || i === 0) && i > 0)
  return n > 0;
}
export function partialAfterBound(xs: number[], n: number): boolean {
  //@ ensures \result ==> forall(i: nat, i < n && xs[0] <= i ==> i >= 0)
  return false;
}
export function helperPlus(x: number): number {
  //@ ensures \result === x + 1
  return x + 1;
}
export function exactNat(n: number): number {
  //@ type \result nat
  //@ ensures \result <= n && n <= \result
  return n;
}
export function exactNatQuant(n: number): boolean {
  //@ ensures \result === exists(i: nat, i <= n && n <= i && i > 0)
  return n > 0;
}
export function shiftedExactNat(k: number, n: number, m: number): boolean {
  //@ ensures \result === exists(i: nat, i + k <= n && m <= i && i >= 0)
  return false;
}
export function cappedIndices(xs: number[]): number {
  //@ ensures 0 <= \result && \result <= 6
  //@ ensures \result < xs.length
  return 0;
}
export function natCappedIndices(xs: number[]): number {
  //@ type \result nat
  //@ ensures \result <= 6
  //@ ensures \result < xs.length
  return 0;
}
export function cappedVar(x: number): number {
  //@ ensures 0 <= \result && \result <= 6
  //@ ensures \result === x
  return x;
}
export function shiftedNatZero(k: number, n: number): boolean {
  //@ ensures \result === exists(i: nat, i + k <= n && i === 0)
  return k <= n;
}
export function shiftedNatVar(k: number, n: number, j: number): boolean {
  //@ ensures \result === exists(i: nat, i + k <= n && i === j)
  return j >= 0 && j + k <= n;
}
export function cappedSum(a: number, b: number): number {
  //@ ensures 0 <= \result && \result <= 6
  //@ ensures \result === a + b
  return a + b;
}
export function symbolicRangeSum(lo: number, hi: number, a: number, b: number): number {
  //@ ensures lo <= \result && \result <= hi
  //@ ensures \result === a + b
  return a + b;
}
export function strictSymbolicSum(lo: number, hi: number, a: number, b: number): number {
  //@ ensures lo < \result && \result < hi
  //@ ensures \result === a + b
  return a + b;
}
export function lastIndex(n: number): boolean {
  //@ ensures \result === exists(i: nat, i < n && i === n - 1)
  return n > 0;
}
export function natNegLoSquare(m: number, n: number, k: number): boolean {
  //@ ensures \result === exists(i: nat, m <= i && i <= n && i === k * k)
  return false;
}
export function staticEmptyPoint(a: number, b: number): number {
  //@ ensures 0 <= \result && \result < 0
  //@ ensures \result === a + b
  return 0;
}
export function cappedHelper(x: number): number {
  //@ ensures 0 <= \result && \result <= 6
  //@ ensures \result === helperPlus(x)
  return helperPlus(x);
}
export function cappedMod(a: number, b: number): number {
  //@ ensures 0 <= \result && \result <= 6
  //@ ensures \result === a % b
  return a % b;
}
export function cappedIndex(xs: number[]): number {
  //@ ensures 0 <= \result && \result <= 6
  //@ ensures \result === xs[0]
  return xs[0];
}
export function symbolicRangeMod(lo: number, hi: number, a: number, b: number): number {
  //@ ensures lo <= \result && \result <= hi
  //@ ensures \result === a % b
  return a % b;
}
export function cappedDisj(xs: number[]): number {
  //@ ensures -1 <= \result && \result <= 6
  //@ ensures \result === -1 || (0 <= \result && \result < xs.length)
  return -1;
}
export function nestedDisjExactNat(flag: boolean, n: number): boolean {
  //@ ensures \result === exists(i: nat, (flag && i <= n && n <= i) || i === 0)
  return true;
}
export function natCapMembership(n: number, s: ReadonlySet<number>): boolean {
  //@ ensures \result === forall(i: nat, i <= n && s.has(i) ==> i >= 0)
  return true;
}
export function intCapArrayMembership(xs: number[]): boolean {
  //@ ensures \result === exists(i, -2 <= i && i <= 4 && xs.includes(i) && i > 0)
  return false;
}
`;
  const { cwd, src } = fixture(t, diffSrc);
  const typed = loadTypedInfo(src, { bodies: true });
  const refEmit = emitQuintWithMetadata(typed, "item.ts", { moduleName: "ref_contracts", optimizeDomains: false });
  const optEmit = emitQuintWithMetadata(typed, "item.ts", { moduleName: "opt_contracts", optimizeDomains: true });

  assert.deepEqual(refEmit.diagnostics, []);
  assert.deepEqual(optEmit.diagnostics, []);
  assert.deepEqual(refEmit.emitted.oracles, optEmit.emitted.oracles);

  // Confirm Stage 2 actually changed domains between reference and optimized output.
  const defOf = (code: string, name: string) =>
    code.match(new RegExp(`pure def ${name}[\\s\\S]*?(?=\\n\\n|\\n\\})`))?.[0] ?? "";
  for (const name of ["exactNat_valid", "cappedIndices_valid", "cappedSum_valid", "cappedMod_valid", "cappedDisj_valid"]) {
    assert.notEqual(defOf(refEmit.code, name), defOf(optEmit.code, name), `expected Stage 2 to refine ${name}`);
  }
  assert.match(defOf(refEmit.code, "cappedSum_valid"), /0\.to\(6\)/);
  assert.match(defOf(optEmit.code, "cappedSum_valid"), /Set\(\(a \+ b\)\)/);
  assert.match(defOf(refEmit.code, "natCapMembership_ensures"), /0\.to\(n\)/);
  assert.doesNotMatch(defOf(optEmit.code, "natCapMembership_ensures"), /\.to\(/);

  if (!hasQuint()) {
    t.skip("Quint unavailable");
    return;
  }
  writeFileSync(path.join(cwd, "ref_contracts.qnt"), refEmit.code);
  writeFileSync(path.join(cwd, "opt_contracts.qnt"), optEmit.code);
  writeFileSync(
    path.join(cwd, "diff_probe.qnt"),
    `module diff_probe {
  import ref_contracts as R from "./ref_contracts"
  import opt_contracts as O from "./opt_contracts"

  pure val SMALL = Set(-2, -1, 0, 1, 2, 3, 5)
  pure val LISTS = Set([], [-1], [0, 2], [3, -2, 7], [1, 2, 3, 4, 5, 6, 7, 8])
  pure val SETS = Set(Set(), Set(-3, -1), Set(-1, 0, 2, 7))

  run diffRefVsOptTest = and(
    R::afterUnion_valid == Set(false) and O::afterUnion_valid == Set(false),
    R::beforeUnion_valid == Set(true) and O::beforeUnion_valid == Set(true),
    SMALL.forall(n =>
      R::narrowedUnion_valid(n) == O::narrowedUnion_valid(n) and
      R::partialAfterBound_valid([], n) == O::partialAfterBound_valid([], n) and
      R::exactNat_valid(n) == O::exactNat_valid(n) and
      R::exactNatQuant_valid(n) == O::exactNatQuant_valid(n) and
      R::lastIndex_valid(n) == O::lastIndex_valid(n) and
      R::cappedVar_valid(n) == O::cappedVar_valid(n) and
      R::cappedHelper_valid(n) == O::cappedHelper_valid(n) and
      Set(false, true).forall(f => R::nestedDisjExactNat_valid(f, n) == O::nestedDisjExactNat_valid(f, n))
    ),
    LISTS.forall(xs =>
      R::cappedIndices_valid(xs) == O::cappedIndices_valid(xs) and
      R::natCappedIndices_valid(xs) == O::natCappedIndices_valid(xs) and
      R::cappedIndex_valid(xs) == O::cappedIndex_valid(xs) and
      R::cappedDisj_valid(xs) == O::cappedDisj_valid(xs) and
      R::intCapArrayMembership_valid(xs) == O::intCapArrayMembership_valid(xs)
    ),
    Set(-2, 0, 1, 3).forall(k =>
      Set(-2, 0, 2, 4).forall(n =>
        R::shiftedNatZero_valid(k, n) == O::shiftedNatZero_valid(k, n) and
        Set(-2, 0, 2, 5).forall(j =>
          R::shiftedNatVar_valid(k, n, j) == O::shiftedNatVar_valid(k, n, j) and
          R::shiftedExactNat_valid(k, n, j) == O::shiftedExactNat_valid(k, n, j)
        )
      )
    ),
    Set(-2, 0, 3, 5).forall(a =>
      Set(-2, 0, 2, 4).forall(b =>
        R::cappedSum_valid(a, b) == O::cappedSum_valid(a, b) and
        R::staticEmptyPoint_valid(a, b) == O::staticEmptyPoint_valid(a, b) and
        R::cappedMod_valid(a, b) == O::cappedMod_valid(a, b) and
        Set(-1, 0, 3).forall(lo =>
          Set(-1, 1, 4).forall(hi =>
            R::symbolicRangeSum_valid(lo, hi, a, b) == O::symbolicRangeSum_valid(lo, hi, a, b) and
            R::strictSymbolicSum_valid(lo, hi, a, b) == O::strictSymbolicSum_valid(lo, hi, a, b) and
            R::symbolicRangeMod_valid(lo, hi, a, b) == O::symbolicRangeMod_valid(lo, hi, a, b)
          )
        )
      )
    ),
    Set(-2, 0, 2).forall(m =>
      Set(-1, 0, 4).forall(n =>
        Set(-2, 0, 2).forall(k => R::natNegLoSquare_valid(m, n, k) == O::natNegLoSquare_valid(m, n, k))
      )
    ),
    Set(-1, 0, 3).forall(n =>
      SETS.forall(s => R::natCapMembership_valid(n, s) == O::natCapMembership_valid(n, s))
    )
  )
}
`,
  );

  for (const backend of ["typescript", "rust"] as const) {
    const res = spawnSync("quint", ["test", "diff_probe.qnt", `--backend=${backend}`, "--seed=0x42"], {
      cwd,
      encoding: "utf8",
    });
    if (backend === "rust" && res.status !== 0 && isBackendUnavailable(res.stdout, res.stderr)) {
      continue;
    }
    assert.equal(res.status, 0, `differential ref vs opt (${backend}) failed:\n${res.stdout}\n${res.stderr}`);
  }
});

test("disjunction branch guarding is decoupled from exactness across quantifiers and _valid", t => {
  const srcText = String.raw`
export function threshold(): number {
  //@ ensures 1 <= \result && \result <= 3
  return 1;
}
export function low(x: number): number {
  //@ requires x >= threshold()
  //@ ensures \result === x
  return x;
}
// Non-exact quantifier disjunction branches must still guard non-overflow-free domains.
export function nonExactSquare(flag: boolean, k: number): boolean {
  //@ ensures \result === exists(i, (flag && i === k * k && i > 0) || i === 0)
  return true;
}
export function nonExactSquareGt(flag: boolean, other: boolean, k: number): boolean {
  //@ ensures \result === exists(i, (flag && i === k * k && i > 10) || (other && i === 5))
  return false;
}
export function nonExactForall(flag: boolean, k: number): boolean {
  //@ ensures \result === forall(i, (flag && i === k * k && i > 0) || i === 0 ==> i >= 0)
  return true;
}
export function nestedNonExact(flag: boolean, k: number): boolean {
  //@ ensures \result === exists(i, (flag && ((i === k * k && i > 0) || i === 1)) || i === 0)
  return true;
}
// The first branch already covers the second branch's candidate when n = -1.
// Domain construction must not force the skipped multiplication.
export function skippedGuard(k: number, n: number): number {
  //@ ensures \result === 0 || (k * k > 0 && \result === n + 1)
  return 0;
}
export function skippedQuantGuard(k: number, n: number): boolean {
  //@ ensures \result === exists(i, i === 0 || (k * k > 0 && i === n + 1 && i >= 0))
  return true;
}
export function skippedForallGuard(k: number, n: number): boolean {
  //@ ensures \result === forall(i, (i === 0 || (k * k > 0 && i === n + 1 && i >= 0)) ==> i >= 0)
  return true;
}
export function onlyZeroGuard(k: number, n: number): number {
  //@ ensures !(\result < 0) && \result <= 0
  //@ ensures \result === 0 || (k * k > 0 && \result === n + 1)
  return 0;
}
export function safeFirst(flag: boolean, k: number, n: number): number {
  //@ ensures \result === 0 || (flag && k * k > 0 && \result === n + 1)
  return 0;
}
export function overflowFreeNonExact(k: number): boolean {
  //@ ensures \result === exists(i, i === 0 || (k * k > 0 && i === 1 && i > 0))
  return true;
}
export function overflowFreeRangeNonExact(k: number): boolean {
  //@ ensures \result === exists(i, i === 0 || (k * k > 0 && 0 <= i && i <= 0 && i >= 0))
  return true;
}
export function overflowFreeResultRange(k: number): number {
  //@ ensures \result === 0 || (k * k > 0 && 0 <= \result && \result <= 0 && \result >= 0)
  return 0;
}
export function shiftedNatNonExact(flag: boolean, k: number, n: number, x: number): boolean {
  //@ ensures \result === exists(i: nat, (flag && i + k <= n && i === x) || i === 0)
  return true;
}
export function nestedOverflowFreeUnion(m: number, k: number): boolean {
  //@ ensures \result === exists(i, i === 0 || (m * m > 0 && ((k * k > 0 && i === 0 && i >= 0) || i === 0) && i >= 0))
  return true;
}
export function nestedExactGuardedUnion(flag: boolean, k: number): boolean {
  //@ ensures \result === exists(i, (flag && ((k * k > 0 && i === 1) || i === 0) && i >= 0) || i === 2)
  return true;
}
export function nonExactUntrustedPrefix(xs: number[]): boolean {
  //@ ensures forall(i, (\result && i === 0 && i >= 0) || (\result && i === 1 && i >= 0) ==> xs[0] > 0)
  return false;
}
// _valid disjunctions and top-level conjunctions guard non-overflow-free domains with safe prefixes.
export function flagOrSquare(flag: boolean, k: number): number {
  //@ ensures (flag && \result === k * k) || \result === 0
  return 0;
}
export function flagOrSquareNonExact(flag: boolean, k: number): number {
  //@ ensures (flag && \result === k * k && \result > 0) || \result === 0
  return 0;
}
export function posOrSquare(xs: number[], k: number): number {
  //@ ensures \result === 0 || (xs[0] > 0 && \result === k * k)
  return 0;
}
export function firstBranchPosOrSquare(xs: number[], k: number): number {
  //@ requires xs.length > 0
  //@ ensures (xs[0] > 0 && \result === k * k) || \result === 0
  return 0;
}
export function precededDisjPosOrSquare(xs: number[], k: number): number {
  //@ ensures \result >= 0
  //@ ensures (xs[0] > 0 && \result === k * k) || \result === 0
  return 0;
}
export function guardedSquare(flag: boolean, k: number): number {
  //@ ensures flag
  //@ ensures \result === k * k
  return k * k;
}
export function lowPrefixSquare(x: number, k: number): number {
  //@ requires x >= threshold()
  //@ ensures low(x) > 0
  //@ ensures \result === k * k
  return k * k;
}
export function laterArithPrefix(n: number, k: number): boolean {
  //@ ensures \result === exists(i, (i < 0 && i === k * k && n - 1 > 0) || i === 0)
  return true;
}
export function resultLaterArithPrefix(n: number, k: number): number {
  //@ ensures (\result < 0 && \result === k * k && n - 1 > 0) || \result === 0
  return 0;
}
`;
  const { cwd, src } = fixture(t, srcText);
  const typed = loadTypedInfo(src, { bodies: true });
  const refEmit = emitQuintWithMetadata(typed, "item.ts", { moduleName: "ref_contracts", optimizeDomains: false });
  const optEmit = emitQuintWithMetadata(typed, "item.ts", { moduleName: "opt_contracts", optimizeDomains: true });
  assert.deepEqual(refEmit.diagnostics, []);
  assert.deepEqual(optEmit.diagnostics, []);
  // Non-total leading prefix in top-level `_valid` must not leak `model_threshold`.
  assert.equal(optEmit.emitted.parameters.lowPrefixSquare_ensures, undefined);
  assert.equal(optEmit.emitted.parameters.lowPrefixSquare_valid, undefined);

  if (!hasQuint()) {
    t.skip("Quint unavailable");
    return;
  }
  writeFileSync(path.join(cwd, "ref_contracts.qnt"), refEmit.code);
  writeFileSync(path.join(cwd, "opt_contracts.qnt"), optEmit.code);
  writeFileSync(
    path.join(cwd, "disj_probe.qnt"),
    `module disj_probe {
  import ref_contracts as R from "./ref_contracts"
  import opt_contracts as O from "./opt_contracts"

  run disjGuardTest = and(
    R::nonExactSquare_valid(false, 4000000000) == Set(true),
    O::nonExactSquare_valid(false, 4000000000) == Set(true),
    O::nonExactSquare_valid(true, 3) == Set(true),
    O::nonExactSquareGt_valid(false, false, 4000000000) == Set(false),
    O::nonExactSquareGt_valid(false, true, 4000000000) == Set(true),
    O::nonExactSquareGt_valid(true, false, 3) == Set(false),
    O::nonExactSquareGt_valid(true, false, 4) == Set(true),
    R::nonExactForall_valid(false, 4000000000) == Set(true),
    O::nonExactForall_valid(false, 4000000000) == Set(true),
    R::nestedNonExact_valid(false, 4000000000) == Set(true),
    O::nestedNonExact_valid(false, 4000000000) == Set(true),
    R::skippedGuard_valid(4000000000, -1) == Set(0),
    O::skippedGuard_valid(4000000000, -1) == Set(0),
    R::skippedQuantGuard_valid(4000000000, -1) == Set(true),
    O::skippedQuantGuard_valid(4000000000, -1) == Set(true),
    R::skippedForallGuard_valid(4000000000, -1) == Set(true),
    O::skippedForallGuard_valid(4000000000, -1) == Set(true),
    R::onlyZeroGuard_valid(4000000000, 2) == Set(0),
    O::onlyZeroGuard_valid(4000000000, 2) == Set(0),
    O::skippedGuard_valid(1, 2) == Set(0, 3),
    O::skippedGuard_valid(0, 2) == Set(0),
    O::safeFirst_valid(false, 4000000000, 9223372036854775807) == Set(0),
    O::safeFirst_valid(true, 4000000000, -1) == Set(0),
    O::overflowFreeNonExact_valid(4000000000) == Set(true),
    O::overflowFreeRangeNonExact_valid(4000000000) == Set(true),
    O::overflowFreeResultRange_valid(4000000000) == Set(0),
    R::shiftedNatNonExact_valid(false, -1, 9223372036854775807, 5) == Set(true),
    O::shiftedNatNonExact_valid(false, -1, 9223372036854775807, 5) == Set(true),
    O::nestedOverflowFreeUnion_valid(4000000000, 4000000000) == Set(true),
    R::nestedExactGuardedUnion_valid(false, 4000000000) == Set(true),
    O::nestedExactGuardedUnion_valid(false, 4000000000) == Set(true),
    O::nonExactUntrustedPrefix_valid([]) == Set(false),
    O::nonExactUntrustedPrefix_valid([5]) == Set(false, true),
    R::flagOrSquare_valid(false, 4000000000) == Set(0),
    O::flagOrSquare_valid(false, 4000000000) == Set(0),
    O::flagOrSquare_valid(true, 3) == Set(0, 9),
    R::flagOrSquareNonExact_valid(false, 4000000000) == Set(0),
    O::flagOrSquareNonExact_valid(false, 4000000000) == Set(0),
    O::flagOrSquareNonExact_valid(true, 0) == Set(0),
    O::flagOrSquareNonExact_valid(true, 3) == Set(0, 9),
    R::posOrSquare_valid([], 4000000000) == Set(0),
    O::posOrSquare_valid([], 4000000000) == Set(0),
    O::posOrSquare_valid([-1], 4000000000) == Set(0),
    O::posOrSquare_valid([5], 3) == Set(0, 9),
    R::firstBranchPosOrSquare_valid([-1], 4000000000) == Set(0),
    O::firstBranchPosOrSquare_valid([-1], 4000000000) == Set(0),
    O::firstBranchPosOrSquare_valid([5], 3) == Set(0, 9),
    R::precededDisjPosOrSquare_valid([], 4000000000) == Set(),
    O::precededDisjPosOrSquare_valid([], 4000000000) == Set(),
    O::precededDisjPosOrSquare_valid([-1], 4000000000) == Set(0),
    O::precededDisjPosOrSquare_valid([5], 3) == Set(0, 9),
    R::guardedSquare_valid(false, 4000000000) == Set(),
    O::guardedSquare_valid(false, 4000000000) == Set(),
    O::guardedSquare_valid(true, 3) == Set(9),
    O::lowPrefixSquare_valid(0, 4000000000) == Set(),
    O::lowPrefixSquare_valid(5, 3) == Set(9),
    O::laterArithPrefix_valid(-9223372036854775807 - 1, 3) == Set(true),
    O::resultLaterArithPrefix_valid(-9223372036854775807 - 1, 3) == Set(0)
  )
}
`,
  );
  for (const backend of ["typescript", "rust"] as const) {
    const res = spawnSync("quint", ["test", "disj_probe.qnt", `--backend=${backend}`, "--seed=0x42"], {
      cwd,
      encoding: "utf8",
    });
    if (backend === "rust" && res.status !== 0 && isBackendUnavailable(res.stdout, res.stderr)) {
      continue;
    }
    assert.equal(res.status, 0, `disj_probe (${backend}) failed:\n${res.stdout}\n${res.stderr}`);
  }
});

test("nested guarded unions avoid exponential traversal", t => {
  let guard = "i === 1";
  for (let n = 0; n < 22; n++) guard = `(flag && (${guard}) && i >= 0) || i === 0`;
  const { src } = fixture(t, String.raw`
export function nested(flag: boolean): boolean {
  //@ ensures \result === exists(i, ${guard})
  return true;
}
`);
  const typed = loadTypedInfo(src, { bodies: true });
  const start = performance.now();
  emitQuintFile(typed, "item.ts");
  const elapsed = performance.now() - start;
  assert.ok(elapsed < 1500, `22 nested unions took ${elapsed.toFixed(0)}ms to emit`);
});
