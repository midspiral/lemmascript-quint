/**
 * Clause-by-clause contract-adequacy / mutation testing runner.
 *
 * Generalizes the manual weakened-contract experiment from Quintet and Folio:
 *   1. Loads the Typed IR once via `lsc info --typed --bodies`.
 *   2. Verifies the baseline contracts pass `quint typecheck` + `quint run`.
 *   3. For each `//@ ensures` clause on each selected function, removes that
 *      single clause from the Typed IR, regenerates `.contracts.qnt` into an
 *      isolated temporary copy of the project's spec/contract paths, and runs
 *      Quint against the target invariant.
 *   4. Classifies every clause as:
 *        - `killed`:          Quint found a counterexample violating the invariant.
 *        - `survived`:        Quint explored all samples with no violation
 *                             (redundant, unreachable, or masked by the model's domain).
 *        - `emit-error`:      Removing the clause broke strict Quint emission
 *                             (e.g. removed a definitional helper needed downstream).
 *        - `typecheck-error`: Mutated module failed `quint typecheck`.
 *        - `runtime-error`:   Mutated module typechecked, but Quint exited with a
 *                             runtime error during checking (e.g. out-of-bounds index).
 */

import { spawnSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import {
  closeSync,
  cpSync,
  existsSync,
  fstatSync,
  mkdirSync,
  mkdtempSync,
  openSync,
  readdirSync,
  readFileSync,
  readSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import {
  emitQuintWithMetadata,
  QuintEmitError,
  type FrozenCandidateUniverse,
  type InternalQuintEmitOptions,
  type QuintEmitMetadata,
  type QuintEmitResult,
} from "./emit.js";
import { loadTypedInfo, type TExpr, type TypedFnInfo, type TypedInfoOutput } from "./typed-info.js";

export type MutationStatus = "killed" | "survived" | "emit-error" | "typecheck-error" | "runtime-error";

export interface MutationExplainBounds {
  mode: "simulate" | "verify";
  backend?: "typescript" | "rust";
  verifier?: "apalache" | "tlc";
  maxSamples?: number;
  maxSteps: number;
  seed?: string;
}

export interface MutationExplainWitness {
  /** Quint-formatted evaluated argument tuple (e.g. `("open", "open", "v1", "", [], Set("A", "B", "C"))`). */
  args: string;
  /** Boolean answers permitted by the original contract on `args`. */
  originalAnswers: boolean[];
  /** Boolean answers permitted by the mutated contract on `args`. */
  mutatedAnswers: boolean[];
  /** Quint-formatted original answer set (e.g. `Set(false)`). */
  originalSet: string;
  /** Quint-formatted mutated answer set (e.g. `Set(true)`). */
  mutatedSet: string;
}

export type MutationExplanation =
  | {
      kind: "difference";
      helper: string;
      witness: MutationExplainWitness;
      bounds: MutationExplainBounds;
    }
  | {
      kind: "none-observed";
      helper: string;
      reason: string;
      bounds: MutationExplainBounds;
    }
  | {
      kind: "unavailable";
      helper?: string;
      reason: string;
      bounds: MutationExplainBounds;
    };

export interface ClauseMutationResult {
  fn: string;
  clauseIndex: number;
  /** Present when mutating an individual conjunct inside a definitional `\result === (A && B && ...)` clause. */
  subClauseIndex?: number;
  /** Display label such as `fn[0]` or `fn[0.2]` for sub-conjunct mutations. */
  clauseLabel?: string;
  /** Emitted Quint expression of the removed ensures clause or conjunct (for clear reporting). */
  clausePreview: string;
  status: MutationStatus;
  durationMs: number;
  counterexampleSteps?: number;
  detail?: string;
  /** Present on surviving mutations when `explain: true` is requested. */
  explanation?: MutationExplanation;
}

export interface MutationReport {
  sourceFile: string;
  specFile: string;
  main?: string;
  invariant: string;
  baselineOk: boolean;
  baselineError?: string;
  summary: {
    total: number;
    killed: number;
    survived: number;
    emitError: number;
    typecheckError: number;
    runtimeError: number;
  };
  results: ClauseMutationResult[];
}

export interface MutateContractsOptions {
  /** Path to the verified TypeScript source file (e.g. `src/core.ts`). */
  sourcePath: string;
  /** Path to the Quint protocol spec (e.g. `specs/folio.qnt`). */
  specPath: string;
  /** Quint invariant name to challenge (e.g. `Safety` or `SafetyInv`). */
  invariant: string;
  /** Optional `--main` module in `specPath`. */
  main?: string;
  /** Optional path where the generated `.contracts.qnt` lives (default: `<dir>/<base>.contracts.qnt`). */
  contractsPath?: string;
  /** Optional list of function names to emit into `.contracts.qnt` (passed through to `emitQuintFile`). */
  include?: string[];
  /** Optional list of flat-record function names to generate `<fn>_universe` and `<fn>_candidates` helpers for. */
  candidates?: string[];
  /** Optional list of function names to mutate (default: all emitted functions with `ensures`). */
  functions?: string[];
  /** Number of Quint simulation samples per mutation (default: 200). */
  maxSamples?: number;
  /** Maximum steps per Quint simulation trace (default: 30). */
  maxSteps?: number;
  /** Deterministic Quint seed (default: `"0x42"`). */
  seed?: string;
  /** Simulator backend when `mode === "simulate"` (default: `"typescript"`). */
  backend?: "typescript" | "rust";
  /** Checking mode: `"simulate"` (`quint run`, default) or `"verify"` (`quint verify` via Apalache/TLC). */
  mode?: "simulate" | "verify";
  /** Symbolic verifier backend when `mode === "verify"` (default: `"apalache"`). */
  verifier?: "apalache" | "tlc";
  /** When true, probes supported surviving mutations in a separate sandbox to capture a differing call witness. */
  explain?: boolean;
  /** Optional explicit path to LemmaScript's `lsc`. */
  lscPath?: string;
  /** Working directory for resolving relative paths. */
  cwd?: string;
}

function commonAncestorDir(paths: string[]): string {
  const parts = paths.map(p => path.resolve(p).split(path.sep));
  const minLen = Math.min(...parts.map(a => a.length));
  let common: string[] = [];
  for (let i = 0; i < minLen; i++) {
    const seg = parts[0][i];
    if (parts.every(a => a[i] === seg)) common.push(seg);
    else break;
  }
  const joined = common.join(path.sep);
  return joined || path.sep;
}

function spawnOutput(res: ReturnType<typeof spawnSync>): string {
  const combined = ((res.stdout ? String(res.stdout) : "") + (res.stderr ? String(res.stderr) : "")).trim();
  if (combined) return combined;
  return res.error ? res.error.message : `quint exited with status ${res.status ?? "null"}`;
}

function stripAnsi(s: string): string {
  return s.replace(/\x1b\[[0-9;]*m/g, "");
}

/**
 * Distinguish a genuine Quint invariant violation from runtime or backend errors.
 * Matches Quint's anchored status/error markers rather than loose substrings like
 * "violation" that can appear in file paths or source snippets.
 */
export function isQuintViolationOutput(stdout: string, stderr: string): boolean {
  const cleanOut = stripAnsi(stdout);
  const cleanErr = stripAnsi(stderr);
  if (/^\[error\]\s+Runtime error\b/m.test(cleanOut) || /^error:\s+Runtime error\b/m.test(cleanErr)) {
    return false;
  }
  return (
    /^\[violation\]\s+Found an issue\b/m.test(cleanOut) ||
    /^error:\s+(?:Invariant violated|found a counterexample)\b/im.test(cleanErr)
  );
}

function runQuintOnSandbox(
  sandboxSpec: string,
  sandboxContracts: string,
  opts: {
    main?: string;
    invariant: string;
    maxSamples: number;
    maxSteps: number;
    seed: string;
    backend: string;
    mode: "simulate" | "verify";
    verifier: "apalache" | "tlc";
  },
  traceOut: string,
): { kind: "ok" | "violation" | "typecheck-error" | "error"; output: string; steps?: number } {
  const tc = spawnSync("quint", ["typecheck", sandboxSpec], { encoding: "utf8" });
  if (tc.status !== 0) {
    return { kind: "typecheck-error", output: spawnOutput(tc) };
  }
  // Ensure contracts file itself also typechecks cleanly
  const tcContracts = spawnSync("quint", ["typecheck", sandboxContracts], { encoding: "utf8" });
  if (tcContracts.status !== 0) {
    return { kind: "typecheck-error", output: spawnOutput(tcContracts) };
  }

  const args =
    opts.mode === "verify"
      ? [
          "verify",
          sandboxSpec,
          "--backend", opts.verifier,
          "--invariant", opts.invariant,
          "--max-steps", String(opts.maxSteps),
          "--out-itf", traceOut,
          "--verbosity", "1",
        ]
      : [
          "run",
          sandboxSpec,
          "--backend", opts.backend,
          "--invariant", opts.invariant,
          "--max-samples", String(opts.maxSamples),
          "--max-steps", String(opts.maxSteps),
          "--seed", opts.seed,
          "--out-itf", traceOut,
          "--verbosity", "1",
        ];
  if (opts.main) args.push("--main", opts.main);

  const run = spawnSync("quint", args, { encoding: "utf8" });
  const stdout = run.stdout ? String(run.stdout) : "";
  const stderr = run.stderr ? String(run.stderr) : "";
  const output = spawnOutput(run);
  if (run.status === 0) {
    return { kind: "ok", output };
  }
  if (isQuintViolationOutput(stdout, stderr)) {
    let steps: number | undefined;
    if (existsSync(traceOut)) {
      try {
        const itf = JSON.parse(readFileSync(traceOut, "utf8")) as { states?: unknown[] };
        steps = itf.states?.length;
      } catch {
        // ignore trace parse error
      }
    }
    return { kind: "violation", output, steps };
  }
  return { kind: "error", output };
}

/** Extract emitted `ensures` clause lines for a function from baseline Quint text. */
function extractClausePreviews(baselineQuint: string, fnName: string): string[] {
  const escaped = fnName.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const re = new RegExp(`pure def ${escaped}_ensures\\([^\\n]*\\): bool =\\n([\\s\\S]*?)\\n\\n`);
  const m = baselineQuint.match(re);
  if (!m) return [];
  return m[1]
    .split(" and\n")
    .map(line => line.trim())
    .filter(Boolean);
}

function isResultVar(e: TExpr): boolean {
  return e.kind === "var" && (e as { name: string }).name === "\\result";
}

function flattenConjuncts(e: TExpr): TExpr[] {
  if (e.kind === "binop" && (e as { op: string }).op === "&&") {
    const b = e as Extract<TExpr, { kind: "binop" }>;
    return [...flattenConjuncts(b.left), ...flattenConjuncts(b.right)];
  }
  return [e];
}

function rebuildConjunction(items: TExpr[]): TExpr {
  return items.reduce((left, right): TExpr => ({
    kind: "binop",
    op: "&&",
    left,
    right,
    ty: { kind: "bool" },
  }));
}

function extractDefinitionalEquality(
  clause: TExpr,
): { resultOnLeft: boolean; op: string; rhs: TExpr; ty: TExpr["ty"] } | null {
  if (clause.kind !== "binop") return null;
  const b = clause as Extract<TExpr, { kind: "binop" }>;
  if (b.op !== "===" && b.op !== "==" && b.op !== "<==>") return null;
  if (isResultVar(b.left)) {
    return { resultOnLeft: true, op: b.op, rhs: b.right, ty: b.ty };
  }
  if (isResultVar(b.right)) {
    return { resultOnLeft: false, op: b.op, rhs: b.left, ty: b.ty };
  }
  return null;
}

function formatExprPreview(e: TExpr): string {
  switch (e.kind) {
    case "var":
      return (e as Extract<TExpr, { kind: "var" }>).name;
    case "num":
      return String((e as Extract<TExpr, { kind: "num" }>).value);
    case "bigint":
      return String((e as Extract<TExpr, { kind: "bigint" }>).value);
    case "str":
      return JSON.stringify((e as Extract<TExpr, { kind: "str" }>).value);
    case "bool":
      return String((e as Extract<TExpr, { kind: "bool" }>).value);
    case "field": {
      const f = e as Extract<TExpr, { kind: "field" }>;
      return `${formatExprPreview(f.obj)}.${f.field}`;
    }
    case "index": {
      const ix = e as Extract<TExpr, { kind: "index" }>;
      return `${formatExprPreview(ix.obj)}[${formatExprPreview(ix.idx)}]`;
    }
    case "unop": {
      const u = e as Extract<TExpr, { kind: "unop" }>;
      return `${u.op}${formatExprPreview(u.expr)}`;
    }
    case "binop": {
      const b = e as Extract<TExpr, { kind: "binop" }>;
      return `(${formatExprPreview(b.left)} ${b.op} ${formatExprPreview(b.right)})`;
    }
    case "call": {
      const c = e as Extract<TExpr, { kind: "call" }>;
      return `${formatExprPreview(c.fn)}(${c.args.map(formatExprPreview).join(", ")})`;
    }
    default:
      return e.kind;
  }
}

interface MutationCandidate {
  clauseIndex: number;
  subClauseIndex?: number;
  clauseLabel: string;
  clausePreview: string;
  mutatedEnsures: TExpr[];
}

function buildFunctionMutations(fnName: string, ensures: TExpr[], previews: string[]): MutationCandidate[] {
  const out: MutationCandidate[] = [];
  for (let cIdx = 0; cIdx < ensures.length; cIdx++) {
    const clause = ensures[cIdx];
    const defEq = extractDefinitionalEquality(clause);
    if (defEq) {
      const conjuncts = flattenConjuncts(defEq.rhs);
      if (conjuncts.length >= 2) {
        for (let subIdx = 0; subIdx < conjuncts.length; subIdx++) {
          const remaining = rebuildConjunction(conjuncts.filter((_, j) => j !== subIdx));
          const resultVar: TExpr = { kind: "var", name: "\\result", ty: { kind: "bool" } };
          const mutatedClause: TExpr = {
            kind: "binop",
            op: defEq.op,
            left: defEq.resultOnLeft ? resultVar : remaining,
            right: defEq.resultOnLeft ? remaining : resultVar,
            ty: defEq.ty ?? { kind: "bool" },
          };
          out.push({
            clauseIndex: cIdx,
            subClauseIndex: subIdx,
            clauseLabel: `${fnName}[${cIdx}.${subIdx}]`,
            clausePreview: `drop conjunct ${formatExprPreview(conjuncts[subIdx])}`,
            mutatedEnsures: ensures.map((e, j) => (j === cIdx ? mutatedClause : e)),
          });
        }
        continue;
      }
    }

    out.push({
      clauseIndex: cIdx,
      clauseLabel: `${fnName}[${cIdx}]`,
      clausePreview: previews[cIdx] ?? `ensures[${cIdx}]`,
      mutatedEnsures: ensures.filter((_, j) => j !== cIdx),
    });
  }
  return out;
}

function emitStrictWithMetadata(
  mod: TypedInfoOutput,
  sourceName: string,
  opts: InternalQuintEmitOptions,
): QuintEmitResult & { meta: QuintEmitMetadata } {
  const res = emitQuintWithMetadata(mod, sourceName, opts);
  if (res.diagnostics.some(d => d.severity === "error")) {
    throw new QuintEmitError(sourceName, res.diagnostics);
  }
  return res;
}

function findReboundParameters(
  baseline: QuintEmitResult["emitted"],
  mutated: QuintEmitResult["emitted"],
): { def: string; from: string[]; to: string[] }[] {
  const rebound: { def: string; from: string[]; to: string[] }[] = [];
  for (const [def, from] of Object.entries(baseline.parameters)) {
    const to = Object.hasOwn(mutated.parameters, def) ? mutated.parameters[def] : undefined;
    if (Array.isArray(to) && from.length === to.length && from.some((p, i) => p !== to[i])) {
      rebound.push({ def, from, to });
    }
  }
  return rebound;
}

function computeFrozenTransitiveDeps(
  universes: Map<string, FrozenCandidateUniverse>,
  helperCalls: Map<string, string[]>,
): Map<string, Set<string>> {
  const out = new Map<string, Set<string>>();
  for (const [fnName, u] of universes.entries()) {
    const deps = new Set<string>();
    const queue = [...u.localDeps];
    while (queue.length > 0) {
      const dep = queue.shift()!;
      if (deps.has(dep)) continue;
      deps.add(dep);
      for (const next of helperCalls.get(dep) ?? []) {
        if (!deps.has(next)) queue.push(next);
      }
    }
    out.set(fnName, deps);
  }
  return out;
}

function findFrozenDependencyDrift(
  frozenTransitiveDeps: Map<string, Set<string>>,
  baselineHelpers: Map<string, string>,
  mutatedHelpers: Map<string, string>,
): string | null {
  for (const [candFn, deps] of frozenTransitiveDeps) {
    for (const dep of deps) {
      if (mutatedHelpers.get(dep) !== baselineHelpers.get(dep)) {
        return `Frozen candidate universe '${candFn}_universe' depends on helper '${dep}', whose emitted definition changed under this mutation`;
      }
    }
  }
  return null;
}

const PROBE_READ_CHUNK_BYTES = 64 * 1024;
const PROBE_MAX_SCAN_BYTES = 4 * 1024 * 1024;

export function createMutationSandbox(
  absSpec: string,
  absContracts: string,
  prefix: string,
): { sandbox: string; sandboxSpec: string; sandboxContracts: string } {
  const ancestor = commonAncestorDir([path.dirname(absSpec), path.dirname(absContracts)]);
  const relSpec = path.relative(ancestor, absSpec);
  const relContracts = path.relative(ancestor, absContracts);

  const sandbox = mkdtempSync(path.join(tmpdir(), prefix));
  try {
    const sandboxSpec = path.join(sandbox, relSpec);
    const sandboxContracts = path.join(sandbox, relContracts);
    mkdirSync(path.dirname(sandboxSpec), { recursive: true });
    mkdirSync(path.dirname(sandboxContracts), { recursive: true });
    // Copy the directory containing specPath in case the spec imports sibling `.qnt` files.
    cpSync(path.dirname(absSpec), path.dirname(sandboxSpec), { recursive: true });
    // Copy sibling `.qnt` files alongside contractsPath (e.g. other `.contracts.qnt` modules
    // imported by multi-module specs) before overwriting sandboxContracts.
    const contractsDir = path.dirname(absContracts);
    if (existsSync(contractsDir)) {
      for (const entry of readdirSync(contractsDir, { withFileTypes: true })) {
        if (entry.isFile() && entry.name.endsWith(".qnt")) {
          cpSync(path.join(contractsDir, entry.name), path.join(path.dirname(sandboxContracts), entry.name));
        }
      }
    }
    return { sandbox, sandboxSpec, sandboxContracts };
  } catch (err) {
    try {
      rmSync(sandbox, { recursive: true, force: true });
    } catch {
      // best-effort cleanup on partial sandbox creation failure
    }
    throw err;
  }
}

function parseQuintBoolSet(raw: string): boolean[] | null {
  const s = raw.trim();
  if (s === "Set()") return [];
  if (s === "Set(false)") return [false];
  if (s === "Set(true)") return [true];
  if (s === "Set(false, true)" || s === "Set(true, false)") return [false, true];
  return null;
}

function formatQuintBoolSet(values: boolean[]): string {
  return `Set(${values.join(", ")})`;
}

function findLinePrefixIndex(text: string, prefix: string, from = 0): number {
  let pos = from;
  while (pos <= text.length) {
    const hit = text.indexOf(prefix, pos);
    if (hit === -1) return -1;
    if (hit === 0 || text[hit - 1] === "\n") return hit;
    pos = hit + 1;
  }
  return -1;
}

function readProbePrefixFromFile(filePath: string, endMarker: string): { text: string; truncated: boolean } {
  const fd = openSync(filePath, "r");
  try {
    const chunks: Buffer[] = [];
    let totalBytes = 0;
    const buf = Buffer.allocUnsafe(PROBE_READ_CHUNK_BYTES);
    let combined = "";
    while (totalBytes < PROBE_MAX_SCAN_BYTES) {
      const toRead = Math.min(PROBE_READ_CHUNK_BYTES, PROBE_MAX_SCAN_BYTES - totalBytes);
      const n = readSync(fd, buf, 0, toRead, totalBytes);
      if (n <= 0) break;
      chunks.push(Buffer.from(buf.subarray(0, n)));
      totalBytes += n;
      combined = Buffer.concat(chunks).toString("utf8");
      const endIdx = combined.indexOf(endMarker);
      if (endIdx !== -1) {
        return { text: combined.slice(0, endIdx + endMarker.length), truncated: false };
      }
    }
    const statSize = fstatSync(fd).size;
    return { text: combined, truncated: statSize > totalBytes };
  } finally {
    closeSync(fd);
  }
}

export function parseExplainProbeOutput(
  text: string,
  tagToken: string,
  paramCount: number,
  truncated = false,
): { kind: "difference"; witness: MutationExplainWitness } | { kind: "none-observed" } | { kind: "unavailable"; reason: string } {
  const normalized = text.replace(/\r\n/g, "\n");
  const origPrefix = `> __LSQ_ORIG_${tagToken}__ `;
  const mutPrefix = `> __LSQ_MUT_${tagToken}__ `;
  const argsPrefix = `> __LSQ_ARGS_${tagToken}__ `;
  const endLine = `\n> __LSQ_END_${tagToken}__ true`;

  const origIdx = findLinePrefixIndex(normalized, origPrefix);
  if (origIdx === -1) {
    if (truncated) {
      return { kind: "unavailable", reason: "Probe output exceeded scan limit before witness marker" };
    }
    if (
      normalized.includes(`__LSQ_ORIG_${tagToken}__`) ||
      normalized.includes(`__LSQ_MUT_${tagToken}__`) ||
      normalized.includes(`__LSQ_ARGS_${tagToken}__`) ||
      normalized.includes(`__LSQ_END_${tagToken}__`)
    ) {
      return { kind: "unavailable", reason: "Unreadable probe output" };
    }
    return { kind: "none-observed" };
  }

  const origLineEnd = normalized.indexOf("\n", origIdx);
  if (origLineEnd === -1) return { kind: "unavailable", reason: "Unreadable probe output" };
  const origAnswers = parseQuintBoolSet(normalized.slice(origIdx + origPrefix.length, origLineEnd));
  if (!origAnswers) return { kind: "unavailable", reason: "Unreadable original answer set in probe output" };

  const mutStart = origLineEnd + 1;
  if (!normalized.startsWith(mutPrefix, mutStart)) {
    return { kind: "unavailable", reason: "Unreadable probe output (missing mutated answer line)" };
  }
  const mutLineEnd = normalized.indexOf("\n", mutStart);
  if (mutLineEnd === -1) return { kind: "unavailable", reason: "Unreadable probe output" };
  const mutAnswers = parseQuintBoolSet(normalized.slice(mutStart + mutPrefix.length, mutLineEnd));
  if (!mutAnswers) return { kind: "unavailable", reason: "Unreadable mutated answer set in probe output" };

  const originalSet = formatQuintBoolSet(origAnswers);
  const mutatedSet = formatQuintBoolSet(mutAnswers);
  if (originalSet === mutatedSet) {
    return { kind: "unavailable", reason: "Unreadable probe output (identical answer sets reported as differing)" };
  }

  const argsLineStart = mutLineEnd + 1;
  if (!normalized.startsWith(argsPrefix, argsLineStart)) {
    return { kind: "unavailable", reason: "Unreadable probe output (missing arguments line)" };
  }
  const argsContentStart = argsLineStart + argsPrefix.length;
  const endIdx = normalized.indexOf(endLine, argsContentStart);
  if (endIdx === -1) {
    return { kind: "unavailable", reason: "Unreadable probe output (unterminated witness block)" };
  }

  const rawArgs = normalized.slice(argsContentStart, endIdx).trim();
  const args =
    paramCount === 0
      ? "()"
      : paramCount === 1
        ? `(${rawArgs})`
        : rawArgs;

  return {
    kind: "difference",
    witness: {
      args,
      originalAnswers: origAnswers,
      mutatedAnswers: mutAnswers,
      originalSet,
      mutatedSet,
    },
  };
}

export interface ExplainProbeIO {
  createSandbox?: typeof createMutationSandbox;
  openFile?: typeof openSync;
  closeFile?: typeof closeSync;
  writeFile?: typeof writeFileSync;
  readPrefix?: typeof readProbePrefixFromFile;
}

export function explainSurvivingMutation(params: {
  absSource: string;
  absSpec: string;
  absContracts: string;
  fn: TypedFnInfo;
  mutated: TypedInfoOutput;
  baselineOracles: Set<string>;
  mutatedOracles: Set<string>;
  mutEmitOpts: InternalQuintEmitOptions;
  main?: string;
  invariant: string;
  mode: "simulate" | "verify";
  backend: "typescript" | "rust";
  verifier: "apalache" | "tlc";
  maxSamples: number;
  maxSteps: number;
  seed: string;
  io?: ExplainProbeIO;
}): MutationExplanation {
  const bounds: MutationExplainBounds =
    params.mode === "verify"
      ? { mode: "verify", verifier: params.verifier, maxSteps: params.maxSteps }
      : {
          mode: "simulate",
          backend: params.backend,
          maxSamples: params.maxSamples,
          maxSteps: params.maxSteps,
          seed: params.seed,
        };

  if (params.mode !== "simulate" || params.backend !== "typescript") {
    return {
      kind: "unavailable",
      reason: "--explain currently requires simulate mode with the typescript backend",
      bounds,
    };
  }

  const helper = `${params.fn.name}_valid`;
  if (
    params.fn.returnTy.kind !== "bool" ||
    !params.baselineOracles.has(params.fn.name) ||
    !params.mutatedOracles.has(params.fn.name)
  ) {
    return {
      kind: "unavailable",
      reason: `--explain currently supports Boolean _valid helpers only ('${params.fn.name}' is not a Boolean _valid helper)`,
      bounds,
    };
  }

  const createSandbox = params.io?.createSandbox ?? createMutationSandbox;
  const openFile = params.io?.openFile ?? openSync;
  const closeFile = params.io?.closeFile ?? closeSync;
  const writeFile = params.io?.writeFile ?? writeFileSync;
  const readPrefix = params.io?.readPrefix ?? readProbePrefixFromFile;

  const tagToken = randomBytes(8).toString("hex");
  let probeQnt: string;
  try {
    const probeRes = emitStrictWithMetadata(params.mutated, path.basename(params.absSource), {
      ...params.mutEmitOpts,
      explainProbe: {
        fnName: params.fn.name,
        originalFn: params.fn,
        tagToken,
      },
    });
    probeQnt = probeRes.code;
  } catch (err) {
    return {
      kind: "unavailable",
      helper,
      reason: `Failed to emit explain probe: ${err instanceof Error ? err.message : String(err)}`,
      bounds,
    };
  }

  let sandbox: string | null = null;
  let outFd: number | null = null;
  let errFd: number | null = null;
  try {
    const created = createSandbox(params.absSpec, params.absContracts, "ls-quint-explain-");
    sandbox = created.sandbox;
    const { sandboxSpec, sandboxContracts } = created;

    writeFile(sandboxContracts, probeQnt);

    const tcSpec = spawnSync("quint", ["typecheck", sandboxSpec], { encoding: "utf8" });
    if (tcSpec.status !== 0) {
      return {
        kind: "unavailable",
        helper,
        reason: `Explain probe failed quint typecheck: ${spawnOutput(tcSpec).split(/\r?\n/)[0] ?? "typecheck error"}`,
        bounds,
      };
    }
    const tcContracts = spawnSync("quint", ["typecheck", sandboxContracts], { encoding: "utf8" });
    if (tcContracts.status !== 0) {
      return {
        kind: "unavailable",
        helper,
        reason: `Explain probe contracts failed quint typecheck: ${spawnOutput(tcContracts).split(/\r?\n/)[0] ?? "typecheck error"}`,
        bounds,
      };
    }

    const args = [
      "run",
      sandboxSpec,
      "--backend", params.backend,
      "--invariant", params.invariant,
      "--max-samples", String(params.maxSamples),
      "--max-steps", String(params.maxSteps),
      "--seed", params.seed,
      "--verbosity", "0",
    ];
    if (params.main) args.push("--main", params.main);

    const stdoutPath = path.join(sandbox, "probe.stdout.log");
    const stderrPath = path.join(sandbox, "probe.stderr.log");
    outFd = openFile(stdoutPath, "w");
    errFd = openFile(stderrPath, "w");
    const runRes = spawnSync("quint", args, {
      stdio: ["ignore", outFd, errFd],
      env: { ...process.env, NO_COLOR: "1", FORCE_COLOR: "0" },
    });
    closeFile(outFd);
    outFd = null;
    closeFile(errFd);
    errFd = null;

    if (runRes.error) {
      return {
        kind: "unavailable",
        helper,
        reason: `Explain probe failed to run quint: ${runRes.error.message}`,
        bounds,
      };
    }
    if (runRes.status !== 0) {
      let errSnippet = "";
      try {
        if (existsSync(stderrPath)) {
          errSnippet = readFileSync(stderrPath, "utf8").trim().split(/\r?\n/)[0] ?? "";
        }
      } catch {
        // ignore unreadable stderr log
      }
      return {
        kind: "unavailable",
        helper,
        reason: `Explain probe exited with status ${runRes.status}${errSnippet ? `: ${errSnippet}` : ""}`,
        bounds,
      };
    }

    const endMarker = `> __LSQ_END_${tagToken}__ true`;
    const { text, truncated } = readPrefix(stdoutPath, endMarker);
    const parsed = parseExplainProbeOutput(text, tagToken, params.fn.params.length, truncated);
    if (parsed.kind === "difference") {
      return {
        kind: "difference",
        helper,
        witness: parsed.witness,
        bounds,
      };
    }
    if (parsed.kind === "none-observed") {
      return {
        kind: "none-observed",
        helper,
        reason: `No differing call to ${helper} observed within the simulation budget`,
        bounds,
      };
    }
    return {
      kind: "unavailable",
      helper,
      reason: parsed.reason,
      bounds,
    };
  } catch (err) {
    return {
      kind: "unavailable",
      helper,
      reason: `Explain probe failed: ${err instanceof Error ? err.message : String(err)}`,
      bounds,
    };
  } finally {
    if (outFd !== null) {
      try {
        closeFile(outFd);
      } catch {
        // best-effort fd cleanup
      }
    }
    if (errFd !== null) {
      try {
        closeFile(errFd);
      } catch {
        // best-effort fd cleanup
      }
    }
    if (sandbox !== null) {
      try {
        rmSync(sandbox, { recursive: true, force: true });
      } catch {
        // best-effort sandbox cleanup
      }
    }
  }
}

export function mutateContracts(options: MutateContractsOptions): MutationReport {
  const cwd = options.cwd ?? process.cwd();
  const absSource = path.resolve(cwd, options.sourcePath);
  const absSpec = path.resolve(cwd, options.specPath);
  const sourceBase = path.basename(absSource, ".ts");
  const absContracts = options.contractsPath
    ? path.resolve(cwd, options.contractsPath)
    : path.join(path.dirname(absSource), `${sourceBase}.contracts.qnt`);

  const maxSamples = options.maxSamples ?? 200;
  const mode = options.mode ?? "simulate";
  const verifier = options.verifier ?? "apalache";
  const maxSteps = options.maxSteps ?? (mode === "verify" ? 10 : 30);
  const seed = options.seed ?? "0x42";
  const backend = options.backend ?? "typescript";

  const baseEmitOpts: InternalQuintEmitOptions = {};
  if (options.include) baseEmitOpts.include = options.include;
  if (options.candidates && options.candidates.length > 0) baseEmitOpts.candidates = options.candidates;

  const typed = loadTypedInfo(absSource, { lscPath: options.lscPath, bodies: true, cwd });
  const baseline = emitStrictWithMetadata(typed, path.basename(absSource), baseEmitOpts);
  const baselineQnt = baseline.code;
  const baselineOracles = new Set(baseline.emitted.oracles);
  const frozenUniverses = baseline.meta.candidateUniverses.size > 0
    ? baseline.meta.candidateUniverses
    : undefined;
  const frozenTransitiveDeps = computeFrozenTransitiveDeps(
    baseline.meta.candidateUniverses,
    baseline.meta.helperCalls,
  );
  const mutEmitOpts: InternalQuintEmitOptions = frozenUniverses
    ? { ...baseEmitOpts, frozenUniverses }
    : baseEmitOpts;

  // Build an isolated temp workspace preserving the relative path between spec and contracts.
  const { sandbox, sandboxSpec, sandboxContracts } = createMutationSandbox(
    absSpec,
    absContracts,
    "ls-quint-mutate-",
  );
  try {

    // 1. Baseline check
    writeFileSync(sandboxContracts, baselineQnt);
    const baselineTrace = path.join(sandbox, "baseline.itf.json");
    const baselineRun = runQuintOnSandbox(
      sandboxSpec,
      sandboxContracts,
      { main: options.main, invariant: options.invariant, maxSamples, maxSteps, seed, backend, mode, verifier },
      baselineTrace,
    );
    if (baselineRun.kind !== "ok") {
      return {
        sourceFile: absSource,
        specFile: absSpec,
        main: options.main,
        invariant: options.invariant,
        baselineOk: false,
        baselineError: baselineRun.output,
        summary: { total: 0, killed: 0, survived: 0, emitError: 0, typecheckError: 0, runtimeError: 0 },
        results: [],
      };
    }

    // 2. Clause-by-clause mutations
    const includeSet = options.include ? new Set(options.include) : null;
    const fnFilter = options.functions ? new Set(options.functions) : null;
    const results: ClauseMutationResult[] = [];

    for (let fIdx = 0; fIdx < typed.functions.length; fIdx++) {
      const fn = typed.functions[fIdx];
      if (fn.ensures.length === 0) continue;
      if (fnFilter && !fnFilter.has(fn.name)) continue;
      if (!fnFilter && includeSet && !includeSet.has(fn.name)) continue;

      const previews = extractClausePreviews(baselineQnt, fn.name);
      const candidates = buildFunctionMutations(fn.name, fn.ensures, previews);

      for (const cand of candidates) {
        const t0 = Date.now();

        const mutated: TypedInfoOutput = {
          ...typed,
          functions: typed.functions.map((f, i) =>
            i === fIdx ? { ...f, ensures: cand.mutatedEnsures } : f,
          ),
        };

        let mutatedRes: QuintEmitResult & { meta: QuintEmitMetadata };
        try {
          mutatedRes = emitStrictWithMetadata(mutated, path.basename(absSource), mutEmitOpts);
          const driftError = findFrozenDependencyDrift(
            frozenTransitiveDeps,
            baseline.meta.helperDefinitions,
            mutatedRes.meta.helperDefinitions,
          );
          if (driftError) {
            throw new Error(driftError);
          }
        } catch (err) {
          results.push({
            fn: fn.name,
            clauseIndex: cand.clauseIndex,
            subClauseIndex: cand.subClauseIndex,
            clauseLabel: cand.clauseLabel,
            clausePreview: cand.clausePreview,
            status: "emit-error",
            durationMs: Date.now() - t0,
            detail: err instanceof QuintEmitError ? err.message : String(err),
          });
          continue;
        }

        const rebound = findReboundParameters(baseline.emitted, mutatedRes.emitted);
        if (rebound.length > 0) {
          const summary = rebound
            .map(r => `${r.def} ([${r.from.join(", ")}] -> [${r.to.join(", ")}])`)
            .join("; ");
          results.push({
            fn: fn.name,
            clauseIndex: cand.clauseIndex,
            subClauseIndex: cand.subClauseIndex,
            clauseLabel: cand.clauseLabel,
            clausePreview: cand.clausePreview,
            status: "typecheck-error",
            durationMs: Date.now() - t0,
            detail: `Error: mutated contract rebound interpretation parameters for ${summary}`,
          });
          continue;
        }

        const mutatedOracles = new Set(mutatedRes.emitted.oracles);
        writeFileSync(sandboxContracts, mutatedRes.code);
        const traceSuffix = cand.subClauseIndex !== undefined ? `${cand.clauseIndex}_${cand.subClauseIndex}` : `${cand.clauseIndex}`;
        const traceOut = path.join(sandbox, `mut_${fn.name}_${traceSuffix}.itf.json`);
        if (existsSync(traceOut)) rmSync(traceOut);

        const run = runQuintOnSandbox(
          sandboxSpec,
          sandboxContracts,
          { main: options.main, invariant: options.invariant, maxSamples, maxSteps, seed, backend, mode, verifier },
          traceOut,
        );

        const durationMs = Date.now() - t0;
        if (run.kind === "violation") {
          results.push({
            fn: fn.name,
            clauseIndex: cand.clauseIndex,
            subClauseIndex: cand.subClauseIndex,
            clauseLabel: cand.clauseLabel,
            clausePreview: cand.clausePreview,
            status: "killed",
            durationMs,
            counterexampleSteps: run.steps,
          });
        } else if (run.kind === "ok") {
          let explanation: MutationExplanation | undefined;
          if (options.explain) {
            try {
              explanation = explainSurvivingMutation({
                absSource,
                absSpec,
                absContracts,
                fn,
                mutated,
                baselineOracles,
                mutatedOracles,
                mutEmitOpts,
                main: options.main,
                invariant: options.invariant,
                mode,
                backend,
                verifier,
                maxSamples,
                maxSteps,
                seed,
              });
            } catch (err) {
              explanation = {
                kind: "unavailable",
                helper: `${fn.name}_valid`,
                reason: `Explain probe failed: ${err instanceof Error ? err.message : String(err)}`,
                bounds:
                  mode === "verify"
                    ? { mode: "verify", verifier, maxSteps }
                    : { mode: "simulate", backend, maxSamples, maxSteps, seed },
              };
            }
          }
          results.push({
            fn: fn.name,
            clauseIndex: cand.clauseIndex,
            subClauseIndex: cand.subClauseIndex,
            clauseLabel: cand.clauseLabel,
            clausePreview: cand.clausePreview,
            status: "survived",
            durationMs,
            ...(explanation ? { explanation } : {}),
          });
        } else if (run.kind === "typecheck-error") {
          results.push({
            fn: fn.name,
            clauseIndex: cand.clauseIndex,
            subClauseIndex: cand.subClauseIndex,
            clauseLabel: cand.clauseLabel,
            clausePreview: cand.clausePreview,
            status: "typecheck-error",
            durationMs,
            detail: run.output,
          });
        } else {
          results.push({
            fn: fn.name,
            clauseIndex: cand.clauseIndex,
            subClauseIndex: cand.subClauseIndex,
            clauseLabel: cand.clauseLabel,
            clausePreview: cand.clausePreview,
            status: "runtime-error",
            durationMs,
            detail: run.output,
          });
        }
      }
    }

    const summary = {
      total: results.length,
      killed: results.filter(r => r.status === "killed").length,
      survived: results.filter(r => r.status === "survived").length,
      emitError: results.filter(r => r.status === "emit-error").length,
      typecheckError: results.filter(r => r.status === "typecheck-error").length,
      runtimeError: results.filter(r => r.status === "runtime-error").length,
    };

    return {
      sourceFile: absSource,
      specFile: absSpec,
      main: options.main,
      invariant: options.invariant,
      baselineOk: true,
      summary,
      results,
    };
  } finally {
    rmSync(sandbox, { recursive: true, force: true });
  }
}
