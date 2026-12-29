import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { canonicalStringify, decodeITF, decodeNondetPicks, runQuintMBT } from "../src/connect.js";

test("decodeITF preserves exact bigints beyond Number.MAX_SAFE_INTEGER, Sets, Maps, and tuples", () => {
  const huge = "340282366920938463463374607431768211455"; // 2^128 - 1
  const raw = {
    actor: { "#bigint": huge },
    items: { "#set": [{ "#bigint": "2" }, { "#bigint": "1" }] },
    scores: { "#map": [[{ "#bigint": "10" }, "alice"], [{ "#bigint": "20" }, "bob"]] },
    pair: { "#tup": ["x", { "#bigint": "42" }] },
  };

  const decoded = decodeITF(raw) as {
    actor: bigint;
    items: Set<bigint>;
    scores: Map<bigint, string>;
    pair: [string, bigint];
  };

  assert.equal(typeof decoded.actor, "bigint");
  assert.equal(decoded.actor, BigInt(huge));
  assert.ok(decoded.items instanceof Set);
  assert.equal(decoded.items.has(1n), true);
  assert.equal(decoded.items.has(2n), true);
  assert.ok(decoded.scores instanceof Map);
  assert.equal(decoded.scores.get(10n), "alice");
  assert.deepEqual(decoded.pair, ["x", 42n]);
});

test("decodeNondetPicks unwraps Quint Option Some/None values losslessly", () => {
  const picks = decodeNondetPicks({
    r: { tag: "Some", value: { "#bigint": "1" } },
    k: { tag: "None" },
    u: { tag: "Some", value: "alice" },
  });
  assert.deepEqual(picks, { r: 1n, k: undefined, u: "alice" });
});

test("canonicalStringify normalizes object keys and Set/Map order while preserving list order and bigint types", () => {
  assert.equal(
    canonicalStringify({ b: 1n, a: new Set([2n, 1n]) }),
    canonicalStringify({ a: new Set([1n, 2n]), b: 1n }),
  );
  assert.equal(
    canonicalStringify(new Map([["b", 2n], ["a", 1n]])),
    canonicalStringify(new Map([["a", 1n], ["b", 2n]])),
  );
  // Ordered lists remain order-sensitive
  assert.notEqual(canonicalStringify([1n, 2n]), canonicalStringify([2n, 1n]));
  // BigInt, number, and string remain distinct
  assert.notEqual(canonicalStringify(1n), canonicalStringify(1));
  assert.notEqual(canonicalStringify(1n), canonicalStringify("1"));
});

test("MBT rejects a run with no initialized states", async t => {
  if (spawnSync("quint", ["--version"]).status !== 0) return t.skip("Quint unavailable");
  const cwd = mkdtempSync(path.join(tmpdir(), "lsq-empty-"));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  writeFileSync(path.join(cwd, "empty.qnt"), `module empty {
    var x: int
    action init = all { false, x' = 0 }
    action keep = x' = x
    action step = any { keep }
  }`);
  await assert.rejects(runQuintMBT({
    cwd, spec: "empty.qnt", nTraces: 3, maxSteps: 2,
    createDriver: () => ({ step() {}, getState: () => 0n }),
    extractSpecState: state => state.x as bigint,
  }), /no (?:initial|states|traces)|empty (?:run|trace|state)|zero (?:steps|states|traces)/i);
});

test("MBT replays initialized traces cleanly", async t => {
  if (spawnSync("quint", ["--version"]).status !== 0) return t.skip("Quint unavailable");
  const cwd = mkdtempSync(path.join(tmpdir(), "lsq-ok-"));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  writeFileSync(path.join(cwd, "ok.qnt"), `module ok {
    var x: int
    action init = x' = 0
    action inc = x' = x + 1
    action step = any { inc }
  }`);
  const report = await runQuintMBT({
    cwd, spec: "ok.qnt", nTraces: 2, maxSteps: 2,
    createDriver: () => {
      let x = 0n;
      return {
        step(action) { if (action === "inc") x += 1n; },
        getState: () => x,
      };
    },
    extractSpecState: state => state.x as bigint,
  });
  assert.equal(report.tracesReplayed, 2);
  assert.equal(report.totalSteps, 6);
  assert.equal(report.actionCounts.init, 2);
  assert.equal(report.actionCounts.inc, 4);
});
