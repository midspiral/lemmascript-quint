/**
 * Differential translation tests: verify that every Quint construct lowered by
 * `lemmascript-quint` (`emit.ts`) evaluates identically in Quint (`quint test`)
 * and in JavaScript runtime execution across boundary inputs.
 */

import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { emitQuintFile, loadTypedInfo } from "../src/index.js";

function hasQuint(): boolean {
  try {
    execFileSync("quint", ["--version"], { stdio: "ignore" });
    return true;
  } catch {
    return false;
  }
}

interface Item {
  id: number;
  tag: "open" | "closed";
  score: number;
}

const FIXTURE_TS = `
export type Tag = "open" | "closed";

export type Outcome =
  | { tag: "winner"; who: string; votes: number }
  | { tag: "tie" };

export interface Item {
  id: number;
  tag: Tag;
  score: number;
}

export function arith(a: number, b: number): number {
  //@ ensures \\result === (a * 3) - (b + 1)
  return a * 3 - (b + 1);
}

export function boolLogic(a: boolean, b: boolean, c: boolean): boolean {
  //@ ensures \\result === ((a ==> b) && (b <==> c) || !a)
  return ((!a || b) && (b === c)) || !a;
}

export function bumpItem(it: Item, delta: number): Item {
  //@ ensures \\result === (it.tag === "open" ? { ...it, score: it.score + delta } : it)
  return it.tag === "open" ? { ...it, score: it.score + delta } : it;
}

export function countOpen(xs: Item[]): number {
  //@ decreases xs.length
  if (xs.length === 0) return 0;
  const h = xs[0];
  return (h.tag === "open" ? 1 : 0) + countOpen(xs.slice(1));
}

export function sumScores(xs: Item[]): number {
  //@ decreases xs.length
  if (xs.length === 0) return 0;
  return xs[0].score + sumScores(xs.slice(1));
}

export function closeBelow(xs: Item[], cutoff: number): Item[] {
  //@ decreases xs.length
  if (xs.length === 0) return [];
  const h = xs[0];
  const rest = closeBelow(xs.slice(1), cutoff);
  if (h.tag === "open" && h.score < cutoff) {
    return [{ ...h, tag: "closed" }, ...rest];
  }
  return [h, ...rest];
}

export function repeatVal(n: number, v: number): number[] {
  //@ requires n >= 0
  //@ decreases n
  if (n === 0) return [];
  return [v, ...repeatVal(n - 1, v)];
}

export function paintSlice(xs: number[], start: number, k: number, val: number): number[] {
  //@ requires start >= 0 && k >= 0
  //@ decreases xs.length
  if (xs.length === 0) return [];
  if (start === 0) {
    if (k === 0) return xs;
    return [val, ...paintSlice(xs.slice(1), 0, k - 1, val)];
  }
  return [xs[0], ...paintSlice(xs.slice(1), start - 1, k, val)];
}

export function allPositive(xs: number[]): boolean {
  //@ ensures \\result === forall(i, 0 <= i && i < xs.length ==> xs[i] > 0)
  for (let i = 0; i < xs.length; i++) {
    if (xs[i] <= 0) return false;
  }
  return true;
}

export function anyMatch(xs: number[], target: number): boolean {
  //@ ensures \\result === exists(i, 0 <= i && i < xs.length && xs[i] === target)
  for (let i = 0; i < xs.length; i++) {
    if (xs[i] === target) return true;
  }
  return false;
}

export function setAndMapOps(s: ReadonlySet<string>, m: ReadonlyMap<string, number>, k: string): boolean {
  //@ ensures \\result === (s.has(k) && m.has(k) && s.size <= m.size && m.get(k) > 0)
  return s.has(k) && m.has(k) && s.size <= m.size && (m.get(k) ?? 0) > 0;
}

export function allSetPositive(s: ReadonlySet<string>, m: ReadonlyMap<string, number>): boolean {
  //@ ensures \\result === forall(k, k in s ==> (m.has(k) && m.get(k) > 0))
  for (const k of s) {
    if (!m.has(k) || (m.get(k) ?? 0) <= 0) return false;
  }
  return true;
}

export function existsMapAbove(m: ReadonlyMap<string, number>, threshold: number): boolean {
  //@ ensures \\result === exists(k, k in m && m.get(k) >= threshold)
  for (const [, v] of m) {
    if (v >= threshold) return true;
  }
  return false;
}

export function arrayHas(xs: string[], needle: string): boolean {
  //@ ensures \\result === xs.includes(needle)
  return xs.includes(needle);
}

export function makeOutcome(who: string, votes: number): Outcome {
  //@ ensures \\result === (votes > 0 ? { tag: "winner", who, votes } : { tag: "tie" })
  return votes > 0 ? { tag: "winner", who, votes } : { tag: "tie" };
}

export function isWinnerOutcome(o: Outcome): boolean {
  //@ ensures \\result === (o.tag === "winner" && o.votes >= 2)
  return o.tag === "winner" && o.votes >= 2;
}

export function firstActive(ranking: string[], eliminated: ReadonlySet<string>): string {
  //@ decreases ranking.length
  if (ranking.length === 0) return "";
  const h = ranking[0];
  if (!eliminated.has(h)) return h;
  return firstActive(ranking.slice(1), eliminated);
}
`;

// Matching JS reference implementations (exact mirror of FIXTURE_TS)
const js = {
  arith: (a: number, b: number) => a * 3 - (b + 1),
  boolLogic: (a: boolean, b: boolean, c: boolean) => ((!a || b) && b === c) || !a,
  bumpItem: (it: Item, delta: number): Item => (it.tag === "open" ? { ...it, score: it.score + delta } : it),
  countOpen: (xs: Item[]): number => xs.reduce((acc, h) => acc + (h.tag === "open" ? 1 : 0), 0),
  sumScores: (xs: Item[]): number => xs.reduce((acc, h) => acc + h.score, 0),
  closeBelow: (xs: Item[], cutoff: number): Item[] =>
    xs.map(h => (h.tag === "open" && h.score < cutoff ? { ...h, tag: "closed" } : h)),
  repeatVal: (n: number, v: number): number[] => Array.from({ length: n }, () => v),
  paintSlice: (xs: number[], start: number, k: number, val: number): number[] =>
    xs.map((x, i) => (i >= start && i < start + k ? val : x)),
  allPositive: (xs: number[]): boolean => xs.every(x => x > 0),
  anyMatch: (xs: number[], target: number): boolean => xs.includes(target),
  setAndMapOps: (s: Set<string>, m: Map<string, number>, k: string): boolean =>
    s.has(k) && m.has(k) && s.size <= m.size && (m.get(k) ?? 0) > 0,
  allSetPositive: (s: Set<string>, m: Map<string, number>): boolean =>
    [...s].every(k => m.has(k) && (m.get(k) ?? 0) > 0),
  existsMapAbove: (m: Map<string, number>, threshold: number): boolean =>
    [...m.values()].some(v => v >= threshold),
  arrayHas: (xs: string[], needle: string): boolean => xs.includes(needle),
  makeOutcome: (who: string, votes: number) =>
    votes > 0 ? ({ tag: "winner" as const, who, votes }) : ({ tag: "tie" as const }),
  isWinnerOutcome: (o: { tag: "winner"; who: string; votes: number } | { tag: "tie" }) =>
    o.tag === "winner" && o.votes >= 2,
  firstActive: (ranking: string[], eliminated: Set<string>): string =>
    ranking.find(c => !eliminated.has(c)) ?? "",
};

function toQuintVal(v: unknown): string {
  if (typeof v === "boolean" || typeof v === "number") return String(v);
  if (typeof v === "string") return JSON.stringify(v);
  if (v instanceof Set) return `Set(${[...v].map(toQuintVal).join(", ")})`;
  if (v instanceof Map) {
    return `Map(${[...v.entries()].map(([k, val]) => `${toQuintVal(k)} -> ${toQuintVal(val)}`).join(", ")})`;
  }
  if (Array.isArray(v)) return `[${v.map(toQuintVal).join(", ")}]`;
  if (v && typeof v === "object") {
    const entries = Object.entries(v as Record<string, unknown>).map(([k, val]) => `${k}: ${toQuintVal(val)}`);
    return `{ ${entries.join(", ")} }`;
  }
  throw new Error(`Unsupported value: ${String(v)}`);
}

test("differential translation: emitted Quint definitions match JS evaluation on all core constructs", (t) => {
  if (!hasQuint()) {
    t.skip("quint CLI not installed");
    return;
  }

  const dir = mkdtempSync(path.join(tmpdir(), "lsq-diff-"));
  try {
    const tsPath = path.join(dir, "diff_fixture.ts");
    const contractsPath = path.join(dir, "diff_fixture.contracts.qnt");
    const harnessPath = path.join(dir, "diff_harness.qnt");
    writeFileSync(tsPath, FIXTURE_TS);

    const typed = loadTypedInfo(tsPath, { bodies: true });
    const qntContracts = emitQuintFile(typed, "diff_fixture.ts");
    writeFileSync(contractsPath, qntContracts);

    const assertions: string[] = [];

    // 1. Arithmetic over positive, zero, negative inputs
    for (const [a, b] of [[0, 0], [5, 2], [-4, 7], [-3, -9]]) {
      assertions.push(`arith(${a}, ${b}) == ${toQuintVal(js.arith(a, b))}`);
    }

    // 2. Boolean logic over full 2^3 truth table
    for (const a of [false, true]) {
      for (const b of [false, true]) {
        for (const c of [false, true]) {
          assertions.push(`boolLogic(${a}, ${b}, ${c}) == ${toQuintVal(js.boolLogic(a, b, c))}`);
        }
      }
    }

    // 3. Record spreads + conditional
    const items: Item[] = [
      { id: 1, tag: "open", score: 10 },
      { id: 2, tag: "closed", score: 5 },
      { id: 3, tag: "open", score: -2 },
    ];
    for (const it of items) {
      for (const d of [-3, 0, 4]) {
        assertions.push(`bumpItem(${toQuintVal(it)}, ${d}) == ${toQuintVal(js.bumpItem(it, d))}`);
      }
    }

    // 4. Structural folds (countOpen, sumScores) + structural list-map (closeBelow)
    const itemLists: Item[][] = [[], [items[0]], [items[1]], items];
    for (const xs of itemLists) {
      assertions.push(`countOpen(${toQuintVal(xs)}) == ${toQuintVal(js.countOpen(xs))}`);
      assertions.push(`sumScores(${toQuintVal(xs)}) == ${toQuintVal(js.sumScores(xs))}`);
      for (const cutoff of [-5, 5, 11]) {
        assertions.push(`closeBelow(${toQuintVal(xs)}, ${cutoff}) == ${toQuintVal(js.closeBelow(xs, cutoff))}`);
      }
    }

    // 5. Repeat list + slice update
    for (const [n, v] of [[0, 7], [1, -2], [4, 9]]) {
      assertions.push(`repeatVal(${n}, ${v}) == ${toQuintVal(js.repeatVal(n, v))}`);
    }
    const base = [1, 2, 3, 4];
    for (const [xs, start, k, val] of [
      [[], 0, 0, 9],
      [base, 0, 0, 9],
      [base, 0, 2, 9],
      [base, 1, 2, 9],
      [base, 3, 5, 9],
    ] as [number[], number, number, number][]) {
      assertions.push(
        `paintSlice(${toQuintVal(xs)}, ${start}, ${k}, ${val}) == ${toQuintVal(js.paintSlice(xs, start, k, val))}`,
      );
    }

    // 6. Bounded quantifiers (forall / exists)
    const numLists = [[], [1, 2, 3], [1, 0, 3], [-1, 5]];
    for (const xs of numLists) {
      assertions.push(`allPositive(${toQuintVal(xs)}) == ${toQuintVal(js.allPositive(xs))}`);
      for (const target of [-1, 0, 3, 9]) {
        assertions.push(`anyMatch(${toQuintVal(xs)}, ${target}) == ${toQuintVal(js.anyMatch(xs, target))}`);
      }
    }

    // 7. Set, Map, Set/Map-domain quantifiers, and array.includes
    const sets = [new Set<string>(), new Set(["a"]), new Set(["a", "b"]), new Set(["a", "c"])];
    const maps = [
      new Map<string, number>(),
      new Map([["a", 2], ["b", 0]]),
      new Map([["a", 3], ["b", 1]]),
    ];
    for (const s of sets) {
      for (const m of maps) {
        assertions.push(`allSetPositive(${toQuintVal(s)}, ${toQuintVal(m)}) == ${toQuintVal(js.allSetPositive(s, m))}`);
        for (const k of ["a", "b", "c"]) {
          assertions.push(
            `setAndMapOps(${toQuintVal(s)}, ${toQuintVal(m)}, ${toQuintVal(k)}) == ${toQuintVal(js.setAndMapOps(s, m, k))}`,
          );
        }
      }
    }
    for (const m of maps) {
      for (const thresh of [0, 2, 4]) {
        assertions.push(`existsMapAbove(${toQuintVal(m)}, ${thresh}) == ${toQuintVal(js.existsMapAbove(m, thresh))}`);
      }
    }
    for (const xs of [[], ["a"], ["a", "b"]]) {
      for (const needle of ["a", "b", "z"]) {
        assertions.push(`arrayHas(${toQuintVal(xs)}, ${toQuintVal(needle)}) == ${toQuintVal(js.arrayHas(xs, needle))}`);
      }
    }

    // 8. Discriminated-union ADT construction & discriminant/field narrowing
    for (const [who, votes] of [["alice", 0], ["alice", 1], ["bob", 3]] as [string, number][]) {
      const expected = js.isWinnerOutcome(js.makeOutcome(who, votes));
      assertions.push(`isWinnerOutcome(makeOutcome(${toQuintVal(who)}, ${votes})) == ${toQuintVal(expected)}`);
    }

    // 9. First-match structural fold over Set membership
    const rankings = [[], ["a"], ["a", "b", "c"], ["c", "b"]];
    for (const r of rankings) {
      for (const el of [new Set<string>(), new Set(["a"]), new Set(["a", "b"]), new Set(["a", "b", "c"])]) {
        assertions.push(`firstActive(${toQuintVal(r)}, ${toQuintVal(el)}) == ${toQuintVal(js.firstActive(r, el))}`);
      }
    }

    const harness = [
      "module diff_harness {",
      '  import diff_fixture_contracts.* from "./diff_fixture.contracts"',
      "  var _dummy: int",
      "  action init = _dummy' = 0",
      "  action step = _dummy' = _dummy",
      "  run differentialAgreementTest = {",
      "    init.expect(",
      assertions.map(a => `      (${a})`).join(" and\n"),
      "    )",
      "  }",
      "}",
      "",
    ].join("\n");
    writeFileSync(harnessPath, harness);

    const out = execFileSync(
      "quint",
      ["test", harnessPath, "--main=diff_harness", "--backend=typescript", "--max-samples=1"],
      { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] },
    );
    assert.match(out, /differentialAgreementTest/);
    assert.match(out, /1 passing/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
