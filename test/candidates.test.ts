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

const CLI_DIST = path.resolve("dist/cli.js");

// Self-contained Folio-shaped CRDT contract fixture so CI always exercises all acceptance tests
// without depending on a sibling folio-lemmascript checkout or its handwritten builder.
const FOLIO_CORE_FIXTURE = `
export interface Cell {
  id: string;
  deleted: boolean;
  text: string;
  textClock: number;
  textActor: bigint;
  done: boolean;
  doneClock: number;
  doneActor: bigint;
}

export function stampGe(ac: number, aa: bigint, bc: number, ba: bigint): boolean {
  //@ ensures \\result === (ac > bc || (ac === bc && aa >= ba))
  return ac > bc || (ac === bc && aa >= ba);
}

export function compatible(a: Cell, b: Cell): boolean {
  //@ ensures \\result === ((a.textClock !== b.textClock || a.textActor !== b.textActor || a.text === b.text) && (a.doneClock !== b.doneClock || a.doneActor !== b.doneActor || a.done === b.done))
  return (a.textClock !== b.textClock || a.textActor !== b.textActor || a.text === b.text)
    && (a.doneClock !== b.doneClock || a.doneActor !== b.doneActor || a.done === b.done);
}

export function emptyCell(id: string): Cell {
  //@ ensures \\result === { id: id, deleted: false, text: "", textClock: 0, textActor: 0n, done: false, doneClock: 0, doneActor: 0n }
  return { id, deleted: false, text: "", textClock: 0, textActor: 0n, done: false, doneClock: 0, doneActor: 0n };
}

export function mergeCell(a: Cell, b: Cell): Cell {
  //@ requires a.id === b.id
  //@ ensures \\result.id === a.id
  //@ ensures \\result.deleted === (a.deleted || b.deleted)
  //@ ensures \\result.text === (stampGe(a.textClock, a.textActor, b.textClock, b.textActor) ? a.text : b.text)
  //@ ensures \\result.textClock === (stampGe(a.textClock, a.textActor, b.textClock, b.textActor) ? a.textClock : b.textClock)
  //@ ensures \\result.textActor === (stampGe(a.textClock, a.textActor, b.textClock, b.textActor) ? a.textActor : b.textActor)
  //@ ensures \\result.done === (stampGe(a.doneClock, a.doneActor, b.doneClock, b.doneActor) ? a.done : b.done)
  //@ ensures \\result.doneClock === (stampGe(a.doneClock, a.doneActor, b.doneClock, b.doneActor) ? a.doneClock : b.doneClock)
  //@ ensures \\result.doneActor === (stampGe(a.doneClock, a.doneActor, b.doneClock, b.doneActor) ? a.doneActor : b.doneActor)
  const t = stampGe(a.textClock, a.textActor, b.textClock, b.textActor);
  const d = stampGe(a.doneClock, a.doneActor, b.doneClock, b.doneActor);
  return {
    id: a.id, deleted: a.deleted || b.deleted,
    text: t ? a.text : b.text,
    textClock: t ? a.textClock : b.textClock,
    textActor: t ? a.textActor : b.textActor,
    done: d ? a.done : b.done,
    doneClock: d ? a.doneClock : b.doneClock,
    doneActor: d ? a.doneActor : b.doneActor,
  };
}

export function changeText(c: Cell, text: string, clock: number, actor: bigint): Cell {
  //@ ensures \\result === (c.deleted ? c : { ...c, text, textClock: clock, textActor: actor })
  return c.deleted ? c : { ...c, text, textClock: clock, textActor: actor };
}

export function changeDone(c: Cell, done: boolean, clock: number, actor: bigint): Cell {
  //@ ensures \\result === (c.deleted ? c : { ...c, done, doneClock: clock, doneActor: actor })
  return c.deleted ? c : { ...c, done, doneClock: clock, doneActor: actor };
}

export function deleteCell(c: Cell): Cell {
  //@ ensures \\result === { ...c, deleted: true }
  return { ...c, deleted: true };
}
`;

// Self-contained Folio protocol snippet containing both the original handwritten candidate builder
// and generated mergeCell_candidates, plus Folio's compatible / ContractDomain / Safety rules.
const FOLIO_SPEC_HEADER = `module folio {
  import core_contracts.* from "../src/core.contracts"

  type Replica = { cells: List[Cell], durable: List[Cell], clock: int, online: bool, alive: bool, removed: Set[str] }
  type Packet = { id: int, target: int, cells: List[Cell] }
  type World = { replicas: List[Replica], server: List[Cell], messages: List[Packet], delivered: Set[int], nextId: int, serverRemoved: Set[str] }
  var state: World

  pure def initialCell(id: str): Cell = { id: id, deleted: false, text: "Item", textClock: 1, textActor: 9, done: false, doneClock: 1, doneActor: 9 }
  pure val initial = [initialCell("a"), initialCell("b")]
  pure def max2(a: int, b: int): int = if (a > b) a else b
  pure def clockOf(xs: List[Cell]): int = xs.foldl(0, (n, c) => max2(n, max2(c.textClock, c.doneClock)))
  pure def deletions(xs: List[Cell]): Set[str] = xs.indices().filter(i => xs[i].deleted).map(i => xs[i].id)

  pure def candidates(a: Cell, b: Cell): Set[Cell] =
    mergeCell_candidates(a, b)

  pure def handwritten_candidates(a: Cell, b: Cell): Set[Cell] = {
    val bundled = Set("a", "b").map(id =>
      Set(a, b).map(t =>
        Set(a, b).map(d =>
          Set(false, true).map(deleted =>
            { id: id, deleted: deleted, text: t.text, textClock: t.textClock, textActor: t.textActor,
              done: d.done, doneClock: d.doneClock, doneActor: d.doneActor }
          )
        ).flatten()
      ).flatten()
    ).flatten()
    val base = bundled.filter(res => mergeCell_ensures(a, b, res))
    val unbundled = Set(a, b).map(t =>
      Set(a, b).map(d => {
        val c = { id: a.id, deleted: a.deleted or b.deleted,
          text: t.text, textClock: t.textClock, textActor: t.textActor,
          done: d.done, doneClock: d.doneClock, doneActor: d.doneActor }
        Set(
          { ...c, text: a.text }, { ...c, text: b.text },
          { ...c, textClock: a.textClock }, { ...c, textClock: b.textClock },
          { ...c, textActor: a.textActor }, { ...c, textActor: b.textActor },
          { ...c, done: a.done }, { ...c, done: b.done },
          { ...c, doneClock: a.doneClock }, { ...c, doneClock: b.doneClock },
          { ...c, doneActor: a.doneActor }, { ...c, doneActor: b.doneActor }
        )
      }).flatten()
    ).flatten().filter(res => mergeCell_ensures(a, b, res))
    base.union(unbundled)
  }

  pure def merged(a: List[Cell], b: List[Cell]): Set[List[Cell]] =
    candidates(a[0], b[0]).map(x => candidates(a[1], b[1]).map(y => [x, y])).flatten()

  action init = state' = {
    replicas: [0, 1].foldl([], (acc, _r) => acc.append({ cells: initial, durable: initial, clock: 1, online: true, alive: true, removed: Set() })),
    server: initial, messages: [], delivered: Set(), nextId: 0, serverRemoved: Set()
  }

  action rename = {
    nondet r = 0.to(1).oneOf()
    nondet i = 0.to(1).oneOf()
    nondet text = Set("Tea", "Coffee").oneOf()
    val old = state.replicas[r]
    val n = old.clock + 1
    val cell = changeText(old.cells[i], text, n, r + 1)
    val updated = old.cells.replaceAt(i, cell)
    all {
      old.alive, not(old.cells[i].deleted), old.clock < 7,
      state' = { ...state, replicas: state.replicas.replaceAt(r, { ...old, cells: updated, durable: updated, clock: n }) }
    }
  }

  action remove = {
    nondet r = 0.to(1).oneOf()
    nondet i = 0.to(1).oneOf()
    val old = state.replicas[r]
    val updated = old.cells.replaceAt(i, deleteCell(old.cells[i]))
    all {
      old.alive, not(old.cells[i].deleted), old.clock < 7,
      state' = { ...state, replicas: state.replicas.replaceAt(r, { ...old, cells: updated, durable: updated, clock: old.clock + 1, removed: old.removed.union(Set(old.cells[i].id)) }) }
    }
  }

  action send = {
    nondet r = 0.to(1).oneOf()
    val old = state.replicas[r]
    all {
      old.alive, old.online, state.messages.length() < 6,
      state' = { ...state, messages: state.messages.append({ id: state.nextId, target: 2, cells: old.cells }), nextId: state.nextId + 1 }
    }
  }

  action deliver = {
    nondet p = state.messages.indices().oneOf()
    val packet = state.messages[p]
    nondet result = merged(state.server, packet.cells).oneOf()
    state' = { ...state, server: result, serverRemoved: state.serverRemoved.union(deletions(packet.cells)), delivered: state.delivered.union(Set(packet.id)) }
  }

  action step = any { rename, remove, send, deliver }

  val pool = Set(state.server, state.replicas[0].durable, state.replicas[1].durable).union(state.messages.indices().map(i => state.messages[i].cells))
  val ContractDomain = pool.forall(a => pool.forall(b => 0.to(1).forall(i =>
    mergeCell_requires(a[i], b[i]) and compatible(a[i], b[i]) and candidates(a[i], b[i]).size() > 0)))
  val Safety = ContractDomain
    and state.server[0].id == "a" and state.server[1].id == "b"
    and state.serverRemoved.subseteq(deletions(state.server))
    and state.replicas.indices().forall(i => {
      val r = state.replicas[i]
      r.durable[0].id == "a" and r.durable[1].id == "b"
      and r.removed.subseteq(deletions(r.durable))
      and r.clock >= clockOf(r.durable)
      and (r.alive implies r.cells == r.durable)
    })
`;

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
  const re = new RegExp(`  pure (?:def|val) ${fnName}_universe(?:\\([^)]*\\))?: Set\\[[^\\]]+\\] = \\{[\\s\\S]*?\\n  \\}`);
  const match = qnt.match(re);
  assert.ok(match, `expected ${fnName}_universe in emitted Quint`);
  return match[0];
}

// ── Unflagged backwards compatibility & manifest behavior ────

test("unflagged emission stays unchanged and omits emitted.candidates in result and manifest", () => {
  withTempTs("core.ts", FOLIO_CORE_FIXTURE, (srcPath, dir) => {
    const typed = loadTypedInfo(srcPath, { bodies: false });
    const plain = emitQuint(typed, "core.ts");
    const emptyCand = emitQuint(typed, "core.ts", { candidates: [] });

    assert.equal("candidates" in plain.emitted, false, "emitted.candidates must be omitted when unused");
    assert.equal("candidates" in emptyCand.emitted, false, "emitted.candidates must be omitted when empty");
    assert.equal(plain.code, emptyCand.code);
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

    const plainOut = path.join(dir, "plain.qnt");
    const plainManifest = path.join(dir, "plain.manifest.json");
    const candOut = path.join(dir, "cand.qnt");
    const candManifest = path.join(dir, "cand.manifest.json");

    const r1 = spawnSync(
      process.execPath,
      [CLI_DIST, "emit", srcPath, `--out=${plainOut}`, `--manifest=${plainManifest}`],
      { encoding: "utf8" },
    );
    assert.equal(r1.status, 0, r1.stderr);
    const m1 = JSON.parse(readFileSync(plainManifest, "utf8")) as { emitted: Record<string, unknown> };
    assert.equal("candidates" in m1.emitted, false);

    const r2 = spawnSync(
      process.execPath,
      [CLI_DIST, "emit", srcPath, "--candidates=mergeCell", `--out=${candOut}`, `--manifest=${candManifest}`],
      { encoding: "utf8" },
    );
    assert.equal(r2.status, 0, r2.stderr);
    const m2 = JSON.parse(readFileSync(candManifest, "utf8")) as { emitted: Record<string, unknown> };
    assert.deepEqual(m2.emitted.candidates, ["mergeCell"]);
  });
});

// ── Regression tests for review findings ─────────────────────

test("helpers named after Object.prototype keys (valueOf, toString) do not crash ordinary or candidate emission", (t) => {
  const src = `
export interface Box {
  x: number;
  label: string;
}

export function valueOf(n: number): number {
  //@ ensures \\result === n + 1
  return n + 1;
}

export function toString(n: number): number {
  //@ ensures \\result === valueOf(n) + 1
  return valueOf(n) + 1;
}

export function makeBox(n: number, s: string): Box {
  //@ ensures \\result.x === toString(n)
  //@ ensures \\result.label === s
  return { x: toString(n), label: s };
}
`;
  // Ordinary unflagged emission (P1 regression)
  const plain = compileSource("proto.ts", src);
  assert.match(plain, /pure def valueOf\(n: int\): int =/);
  assert.match(plain, /pure def toString\(n: int\): int =/);
  quintTypecheck(plain, "proto_plain.contracts.qnt", t);

  // With --candidates referencing valueOf transitively
  const withCand = compileSource("proto.ts", src, { candidates: ["makeBox"] });
  assert.match(withCand, /pure def makeBox_universe\(/);
  quintTypecheck(withCand, "proto_cand.contracts.qnt", t);

  // Also ensure a candidate function itself named valueOf works cleanly in emit and mutate
  if (!hasQuint()) {
    t.skip("quint CLI unavailable");
    return;
  }
  withTempDir("lsq-proto-mut-", (root) => {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const sourcePath = path.join(root, "src/valof.ts");
    const specPath = path.join(root, "specs/valof.qnt");
    writeFileSync(
      sourcePath,
      [
        "export interface Box { x: number; y: number; }",
        "export function valueOf(a: Box): Box {",
        "  //@ ensures \\result.x === a.x",
        "  //@ ensures \\result.y === a.y",
        "  return { x: a.x, y: a.y };",
        "}",
        "",
      ].join("\n"),
    );
    writeFileSync(
      specPath,
      [
        "module valof {",
        '  import valof_contracts.* from "../src/valof.contracts"',
        "  var cur: Box",
        "  action init = { cur' = { x: 1, y: 2 } }",
        "  action step = {",
        "    nondet picked = valueOf_candidates(cur).oneOf()",
        "    cur' = picked",
        "  }",
        "  val Inv = cur.x == 1 and cur.y == 2",
        "}",
        "",
      ].join("\n"),
    );
    const report = mutateContracts({
      sourcePath,
      specPath,
      main: "valof",
      invariant: "Inv",
      candidates: ["valueOf"],
      maxSamples: 20,
      maxSteps: 5,
      seed: "0x42",
    });
    assert.equal(report.baselineOk, true, report.baselineError);
    assert.equal(report.summary.total, 2);
    assert.equal(report.summary.killed, 2);
  });
});

test("zero-argument record functions emit valid Quint pure vals and work in quint test and mutate", (t) => {
  const src = `
export interface Defaults {
  count: number;
  flag: boolean;
  label: string;
}

export function defaultRecord(): Defaults {
  //@ ensures \\result.count === 0
  //@ ensures \\result.flag === false
  //@ ensures \\result.label === "init"
  return { count: 0, flag: false, label: "init" };
}
`;
  const qnt = compileSource("zero.ts", src, { candidates: ["defaultRecord"] });
  assert.match(qnt, /pure val defaultRecord_universe: Set\[Defaults\] = \{/);
  assert.match(qnt, /pure val defaultRecord_candidates: Set\[Defaults\] =\n    defaultRecord_universe\.filter\(_r => defaultRecord_ensures\(_r\)\)/);
  quintTypecheck(qnt, "zero.contracts.qnt", t);

  if (!hasQuint()) {
    t.skip("quint CLI unavailable");
    return;
  }

  withTempDir("lsq-zero-run-", (root) => {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const sourcePath = path.join(root, "src/zero.ts");
    const contractsPath = path.join(root, "src/zero.contracts.qnt");
    const specPath = path.join(root, "specs/zero.qnt");

    writeFileSync(sourcePath, src);
    writeFileSync(contractsPath, qnt);
    writeFileSync(
      specPath,
      [
        "module zero_spec {",
        '  import zero_contracts.* from "../src/zero.contracts"',
        "  var cur: Defaults",
        '  action init = { cur\' = { count: 0, flag: false, label: "init" } }',
        "  action step = {",
        "    nondet picked = defaultRecord_candidates.oneOf()",
        "    cur' = picked",
        "  }",
        '  val Inv = cur.count == 0 and cur.flag == false and cur.label == "init"',
        "  run checkCandidatesTest = assert(",
        '    defaultRecord_candidates == Set({ count: 0, flag: false, label: "init" }) and',
        '    { count: 1, flag: false, label: "init" }.in(defaultRecord_universe)',
        "  )",
        "}",
        "",
      ].join("\n"),
    );

    execFileSync("quint", ["typecheck", specPath], { stdio: "pipe" });
    execFileSync(
      "quint",
      ["test", specPath, "--main=zero_spec", "--backend=typescript", "--match=checkCandidatesTest", "--max-samples=1"],
      { stdio: "pipe" },
    );

    const report = mutateContracts({
      sourcePath,
      specPath,
      main: "zero_spec",
      invariant: "Inv",
      candidates: ["defaultRecord"],
      maxSamples: 20,
      maxSteps: 5,
      seed: "0x42",
    });
    assert.equal(report.baselineOk, true, report.baselineError);
    assert.equal(report.summary.total, 3);
    assert.equal(report.summary.killed, 3);
  });
});

test("user-defined helpers named _exact, _starts, _b, _v, _r do not collide with generated local bindings", (t) => {
  const src = `
export interface Point {
  x: number;
  y: number;
}

export function _exact(n: number): number {
  //@ ensures \\result === n + 10
  return n + 10;
}

export function _starts(n: number): number {
  //@ ensures \\result === n + 20
  return n + 20;
}

export function _b(n: number): number {
  //@ ensures \\result === n + 1
  return n + 1;
}

export function _v(n: number): number {
  //@ ensures \\result === n + 2
  return n + 2;
}

export function _r(n: number): number {
  //@ ensures \\result === n + 3
  return n + 3;
}

export function buildPoint(n: number): Point {
  //@ ensures \\result.x === _exact(_b(n))
  //@ ensures \\result.y === _starts(_v(_r(n)))
  return { x: _exact(_b(n)), y: _starts(_v(_r(n))) };
}
`;
  const qnt = compileSource("shadow.ts", src, { candidates: ["buildPoint"] });
  assert.match(qnt, /val __exact = \{/);
  assert.match(qnt, /val __starts = Set\(__exact\)/);
  assert.match(qnt, /__starts\.map\(__b =>/);
  assert.match(qnt, /\.map\(__v => \{ \.\.\.__b, x: __v \}\)/);
  assert.match(qnt, /\.filter\(__r => buildPoint_ensures\(n, __r\)\)/);
  quintTypecheck(qnt, "shadow.contracts.qnt", t);

  if (!hasQuint()) {
    t.skip("quint CLI unavailable");
    return;
  }

  withTempDir("lsq-shadow-run-", (root) => {
    const contractsPath = path.join(root, "shadow.contracts.qnt");
    const specPath = path.join(root, "shadow_test.qnt");
    writeFileSync(contractsPath, qnt);
    writeFileSync(
      specPath,
      [
        "module shadow_test {",
        '  import shadow_contracts.* from "./shadow.contracts"',
        "  run evalBuildPoint = assert(buildPoint_candidates(1) == Set({ x: 12, y: 26 }))",
        "}",
        "",
      ].join("\n"),
    );
    execFileSync(
      "quint",
      ["test", specPath, "--main=shadow_test", "--backend=typescript", "--match=evalBuildPoint", "--max-samples=1"],
      { stdio: "pipe" },
    );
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
    "u14.ts",
    `export function ok(x: number): boolean {\n  //@ ensures \\result === (x > 0)\n  return x > 0;\n}\n`,
    (srcPath, dir) => {
      const stale = path.join(dir, "u14.contracts.qnt");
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
  withTempTs("core.ts", FOLIO_CORE_FIXTURE, (srcPath) => {
    const typed = loadTypedInfo(srcPath, { bodies: true });
    const baseline = emitQuintWithMetadata(typed, "core.ts", { candidates: ["mergeCell"] });
    assert.equal(baseline.diagnostics.length, 0);
    const baseUniverse = extractUniverseBlock(baseline.code, "mergeCell");

    const mergeIdx = typed.functions.findIndex(f => f.name === "mergeCell");
    assert.notEqual(mergeIdx, -1);
    const mergeFn = typed.functions[mergeIdx];
    assert.equal(mergeFn.ensures.length, 8, "expected 8 ensures clauses on mergeCell");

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
        "export function guardedBias(n: number): number {",
        "  //@ requires n >= 0",
        "  //@ ensures \\result === n",
        "  //@ ensures \\result >= 0",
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
        "  //@ ensures \\result.y === soloBias(guardedBias(a.y))",
        "  return { x: preferA(a.x, b.x) ? a.x : b.x, y: soloBias(guardedBias(a.y)) };",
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

    // 2b. Definitional helper downgraded to unlowered parameterized function (`guardedBias[0]`) -> emit-error
    const downgradedReport = mutateContracts({
      sourcePath,
      specPath,
      main: "pair",
      invariant: "Inv",
      candidates: ["mergePair"],
      functions: ["guardedBias"],
      maxSamples: 20,
      maxSteps: 5,
      seed: "0x42",
    });
    assert.equal(downgradedReport.baselineOk, true, downgradedReport.baselineError);
    assert.equal(downgradedReport.summary.total, 2);
    const dropDef = downgradedReport.results.find(r => r.clauseIndex === 0);
    assert.equal(dropDef?.status, "emit-error");
    assert.ok(dropDef?.detail?.includes("mergePair_universe") || dropDef?.detail?.includes("guardedBias"));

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

// ── Self-contained deterministic Tea/Coffee collision acceptance test ─

test("Folio acceptance test: deterministic Tea/Coffee collision exposes dropped textActor postcondition", (t) => {
  if (!hasQuint()) {
    t.skip("quint CLI unavailable");
    return;
  }

  withTempDir("lsq-folio-accept-", (root) => {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const corePath = path.join(root, "src/core.ts");
    writeFileSync(corePath, FOLIO_CORE_FIXTURE);

    const typed = loadTypedInfo(corePath, { bodies: true });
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
    writeFileSync(specOut, FOLIO_SPEC_HEADER + deterministicHarness);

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

// ── Self-contained end-to-end Folio mutate --candidates=mergeCell ─

test("mutateContracts with --candidates=mergeCell runs cleanly on self-contained Folio spec", (t) => {
  if (!hasQuint()) {
    t.skip("quint CLI unavailable");
    return;
  }

  withTempDir("lsq-folio-mut-", (root) => {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const coreCopy = path.join(root, "src/core.ts");
    const specCopy = path.join(root, "specs/folio.qnt");
    writeFileSync(coreCopy, FOLIO_CORE_FIXTURE);
    writeFileSync(specCopy, FOLIO_SPEC_HEADER + "}\n");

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

// ── Interaction with 0.2.0 parameterized pure calls (model_<fn>) ─

test("candidates threads model_<fn> parameters for unlowered pure callees and preserves them when frozen", (t) => {
  const src = `
export interface Pair { x: number; y: number; }

export function boundedPick(n: number): number {
  //@ ensures \\result >= 0
  return n >= 0 ? n : 0;
}

export function mergeWithPick(a: Pair, b: Pair): Pair {
  //@ ensures \\result.x === a.x
  //@ ensures \\result.y === boundedPick(a.y)
  return { x: a.x, y: boundedPick(a.y) };
}
`;
  withTempDir("lsq-cand-model-", (root) => {
    mkdirSync(path.join(root, "src"));
    mkdirSync(path.join(root, "specs"));
    const sourcePath = path.join(root, "src/pickpair.ts");
    const specPath = path.join(root, "specs/pickpair.qnt");
    writeFileSync(sourcePath, src);

    const typed = loadTypedInfo(sourcePath, { bodies: true });
    const res = emitQuint(typed, "pickpair.ts", { candidates: ["mergeWithPick"] });
    assert.deepEqual(res.diagnostics, []);
    assert.deepEqual(res.emitted.candidates, ["mergeWithPick"]);
    assert.deepEqual(res.emitted.parameters.mergeWithPick_ensures, ["boundedPick"]);
    assert.deepEqual(res.emitted.parameters.mergeWithPick_universe, ["boundedPick"]);
    assert.deepEqual(res.emitted.parameters.mergeWithPick_candidates, ["boundedPick"]);
    assert.match(res.code, /pure def mergeWithPick_universe\(model_boundedPick: \(int\) => int, a: Pair, b: Pair\): Set\[Pair\] = \{/);
    assert.match(res.code, /pure def mergeWithPick_candidates\(model_boundedPick: \(int\) => int, a: Pair, b: Pair\): Set\[Pair\] =/);
    quintTypecheck(res.code, "pickpair.contracts.qnt", t);

    if (!hasQuint()) {
      t.skip("quint CLI unavailable");
      return;
    }

    writeFileSync(
      specPath,
      [
        "module pickpair {",
        '  import pickpair_contracts.* from "../src/pickpair.contracts"',
        "  pure def idPick(n: int): int = n",
        "  var cur: Pair",
        "  action init = { cur' = { x: 1, y: 2 } }",
        "  action step = {",
        "    nondet picked = mergeWithPick_candidates(idPick, { x: 1, y: 2 }, { x: 3, y: 4 }).oneOf()",
        "    cur' = picked",
        "  }",
        "  val Inv = cur.x == 1 and cur.y == 2",
        "}",
        "",
      ].join("\n"),
    );

    // Mutating mergeWithPick drops its second clause (the only mention of boundedPick in _ensures),
    // yet frozen mergeWithPick_universe retains model_boundedPick so mergeWithPick_candidates keeps
    // its signature, typechecks cleanly, and kills both clauses!
    const report = mutateContracts({
      sourcePath,
      specPath,
      main: "pickpair",
      invariant: "Inv",
      candidates: ["mergeWithPick"],
      functions: ["mergeWithPick"],
      maxSamples: 30,
      maxSteps: 5,
      seed: "0x42",
    });
    assert.equal(report.baselineOk, true, report.baselineError);
    assert.equal(report.summary.total, 2);
    assert.equal(report.summary.emitError, 0);
    assert.equal(report.summary.typecheckError, 0);
    assert.equal(report.summary.killed, 2);

    // Dropping boundedPick's sole ensures clause leaves it uncontracted -> emit-error
    const dropPickReport = mutateContracts({
      sourcePath,
      specPath,
      main: "pickpair",
      invariant: "Inv",
      candidates: ["mergeWithPick"],
      functions: ["boundedPick"],
      maxSamples: 10,
      maxSteps: 3,
      seed: "0x42",
    });
    assert.equal(dropPickReport.baselineOk, true, dropPickReport.baselineError);
    assert.equal(dropPickReport.summary.total, 1);
    assert.equal(dropPickReport.summary.emitError, 1);
    assert.ok(dropPickReport.results[0].detail?.includes("boundedPick"));
  });
});
