/**
 * Shared, lossless TypeScript `quint-connect` MBT harness.
 *
 * Replaces ad-hoc per-project ITF decoders and trace replayers:
 *   - Decodes ITF `#bigint` to exact JS `bigint` by default (never silently
 *     truncates large IDs or arbitrary-precision Quint integers to `number`).
 *   - Preserves `Set`, `Map`, and ordered `List`/tuple distinctions.
 *   - Provides deterministic canonical comparison (`canonicalStringify`) that
 *     sorts object keys, `Set` elements, and `Map` entries without masking
 *     ordered-list differences.
 */

import { execFileSync } from "node:child_process";
import { mkdtempSync, readdirSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";

export interface DecodeITFOptions {
  /** How to decode `#bigint`. Default: `"bigint"` (lossless). */
  bigint?: "bigint" | "number";
  /** How to decode `#set`. Default: `"set"` (preserves unordered set semantics). */
  sets?: "set" | "array";
  /** How to decode `#map`. Default: `"map"` (preserves non-string keys). */
  maps?: "map" | "object";
}

export function decodeITF(v: unknown, options: DecodeITFOptions = {}): unknown {
  const bigintMode = options.bigint ?? "bigint";
  const setMode = options.sets ?? "set";
  const mapMode = options.maps ?? "map";

  const walk = (node: unknown): unknown => {
    if (node === null || typeof node !== "object") return node;
    if (Array.isArray(node)) return node.map(walk);
    const obj = node as Record<string, unknown>;
    if ("#bigint" in obj && typeof obj["#bigint"] === "string") {
      return bigintMode === "number" ? Number(obj["#bigint"]) : BigInt(obj["#bigint"]);
    }
    if ("#tup" in obj && Array.isArray(obj["#tup"])) {
      return obj["#tup"].map(walk);
    }
    if ("#set" in obj && Array.isArray(obj["#set"])) {
      const items = obj["#set"].map(walk);
      return setMode === "set" ? new Set(items) : items;
    }
    if ("#map" in obj && Array.isArray(obj["#map"])) {
      const entries = (obj["#map"] as [unknown, unknown][]).map(([k, val]) => [walk(k), walk(val)] as [unknown, unknown]);
      if (mapMode === "map") return new Map(entries);
      const out: Record<string, unknown> = {};
      for (const [k, val] of entries) out[String(k)] = val;
      return out;
    }
    const out: Record<string, unknown> = {};
    for (const [k, val] of Object.entries(obj)) {
      out[k] = walk(val);
    }
    return out;
  };
  return walk(v);
}

export function decodeNondetPicks(
  rawPicks: unknown,
  options: DecodeITFOptions = {},
): Record<string, unknown> {
  const out: Record<string, unknown> = {};
  if (!rawPicks || typeof rawPicks !== "object") return out;
  for (const [k, v] of Object.entries(rawPicks as Record<string, unknown>)) {
    if (v && typeof v === "object" && (v as Record<string, unknown>).tag === "Some") {
      out[k] = decodeITF((v as Record<string, unknown>).value, options);
    } else if (v && typeof v === "object" && (v as Record<string, unknown>).tag === "None") {
      out[k] = undefined;
    } else {
      out[k] = decodeITF(v, options);
    }
  }
  return out;
}

/**
 * Deterministic, type-preserving canonical stringifier for state comparison.
 * - `bigint` is encoded distinctly (`{"$bigint":"..."}`) so `1n !== 1 !== "1"`.
 * - `Set` elements are canonically sorted.
 * - `Map` entries are sorted by canonical key representation.
 * - Plain objects have sorted keys (eliminating JS insertion-order mismatches).
 * - Arrays preserve element order.
 */
export function canonicalStringify(value: unknown): string {
  const toCanonical = (v: unknown): string => {
    if (v === null) return "null";
    if (v === undefined) return "undefined";
    if (typeof v === "bigint") return `{"$bigint":${JSON.stringify(v.toString())}}`;
    if (typeof v !== "object") return JSON.stringify(v);
    if (Array.isArray(v)) return `[${v.map(toCanonical).join(",")}]`;
    if (v instanceof Set) {
      const items = [...v].map(toCanonical).sort();
      return `{"$set":[${items.join(",")}]}`;
    }
    if (v instanceof Map) {
      const entries = [...v.entries()]
        .map(([k, val]) => `[${toCanonical(k)},${toCanonical(val)}]`)
        .sort();
      return `{"$map":[${entries.join(",")}]}`;
    }
    const obj = v as Record<string, unknown>;
    const keys = Object.keys(obj).sort();
    const pairs = keys
      .filter(k => obj[k] !== undefined)
      .map(k => `${JSON.stringify(k)}:${toCanonical(obj[k])}`);
    return `{${pairs.join(",")}}`;
  };
  return toCanonical(value);
}

export interface GenerateTracesOptions {
  spec: string;
  main?: string;
  nTraces?: number;
  maxSteps?: number;
  seed?: string;
  backend?: "typescript" | "rust";
  invariant?: string;
  cwd?: string;
}

export interface ITFTrace {
  states: Record<string, unknown>[];
  [k: string]: unknown;
}

export function generateTraces(options: GenerateTracesOptions): { name: string; trace: ITFTrace }[] {
  const {
    spec,
    main,
    nTraces = 40,
    maxSteps = 30,
    seed = "0x42",
    backend = "typescript",
    invariant,
    cwd,
  } = options;
  const dir = mkdtempSync(path.join(tmpdir(), "ls-quint-mbt-"));
  try {
    const outPattern = path.join(dir, "trace_{seq}.itf.json");
    const args = [
      "run",
      spec,
      "--backend", backend,
      "--mbt",
      "--n-traces", String(nTraces),
      "--max-samples", String(nTraces),
      "--max-steps", String(maxSteps),
      "--seed", String(seed),
      "--out-itf", outPattern,
      "--verbosity", "0",
    ];
    if (main) args.push("--main", main);
    if (invariant) args.push("--invariant", invariant);
    execFileSync("quint", args, { cwd, stdio: "pipe" });
    const files = readdirSync(dir)
      .filter(f => f.endsWith(".itf.json"))
      .sort();
    return files.map(f => ({
      name: f,
      trace: JSON.parse(readFileSync(path.join(dir, f), "utf8")) as ITFTrace,
    }));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

export interface MBTDriver<State = unknown> {
  step(action: string, picks: Record<string, unknown>): void | Promise<void>;
  getState(): State | Promise<State>;
}

export interface RunQuintMBTOptions<State = unknown> extends GenerateTracesOptions {
  decode?: DecodeITFOptions;
  createDriver: () => MBTDriver<State>;
  extractSpecState: (decodedState: Record<string, unknown>) => State;
  /** Optional list of action names that must each be observed at least once. */
  requiredActions?: string[];
}

export interface MBTReport {
  tracesReplayed: number;
  totalSteps: number;
  actionCounts: Record<string, number>;
}

export async function runQuintMBT<State = unknown>(
  options: RunQuintMBTOptions<State>,
): Promise<MBTReport> {
  const decodeOpts = options.decode ?? {};
  const traces = generateTraces(options);
  if (traces.length === 0) {
    throw new Error(`MBT produced no traces for ${options.spec}`);
  }
  let tracesReplayed = 0;
  let totalSteps = 0;
  const actionCounts: Record<string, number> = {};

  for (let tIdx = 0; tIdx < traces.length; tIdx++) {
    const { name, trace } = traces[tIdx];
    const states = Array.isArray(trace.states) ? trace.states : [];
    if (states.length === 0) continue;
    tracesReplayed += 1;
    const driver = options.createDriver();

    for (let sIdx = 0; sIdx < states.length; sIdx++) {
      const rawState = states[sIdx];
      const action = String(rawState["mbt::actionTaken"]);
      const picks = decodeNondetPicks(rawState["mbt::nondetPicks"], decodeOpts);
      actionCounts[action] = (actionCounts[action] ?? 0) + 1;

      await driver.step(action, picks);

      const decoded = decodeITF(rawState, decodeOpts) as Record<string, unknown>;
      const specState = options.extractSpecState(decoded);
      const implState = await driver.getState();

      const specCanon = canonicalStringify(specState);
      const implCanon = canonicalStringify(implState);
      if (specCanon !== implCanon) {
        throw new Error(
          [
            `MBT state mismatch in ${name} (trace ${tIdx + 1}/${traces.length}) at step ${sIdx}`,
            `  action: ${action}(${canonicalStringify(picks)})`,
            `  spec:   ${specCanon}`,
            `  impl:   ${implCanon}`,
          ].join("\n"),
        );
      }
      totalSteps += 1;
    }
  }

  if (totalSteps === 0) {
    throw new Error(
      `MBT produced no initial states across ${traces.length} empty trace(s) for ${options.spec} (zero states replayed; check that init is enabled)`,
    );
  }

  if (options.requiredActions) {
    const missing = options.requiredActions.filter(a => !(actionCounts[a] > 0));
    if (missing.length > 0) {
      throw new Error(`MBT missing coverage for required action(s): ${missing.join(", ")}`);
    }
  }

  return { tracesReplayed, totalSteps, actionCounts };
}
