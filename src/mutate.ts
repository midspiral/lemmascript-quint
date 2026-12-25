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
import { cpSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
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
import { loadTypedInfo, type TExpr, type TypedInfoOutput } from "./typed-info.js";

export type MutationStatus = "killed" | "survived" | "emit-error" | "typecheck-error" | "runtime-error";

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
  const output = spawnOutput(run);
  if (run.status === 0) {
    return { kind: "ok", output };
  }
  if (/(invariant.*violat|Invariant violated|Found an issue|violation)/i.test(output)) {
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
  const re = new RegExp(`pure def ${fnName}_ensures\\([^)]*\\): bool =\\n([\\s\\S]*?)\\n\\n`);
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

function computeFrozenTransitiveDeps(
  universes: Record<string, FrozenCandidateUniverse>,
  helperCalls: Record<string, string[]>,
): Map<string, Set<string>> {
  const out = new Map<string, Set<string>>();
  for (const [fnName, u] of Object.entries(universes)) {
    const deps = new Set<string>();
    const queue = [...u.localDeps];
    while (queue.length > 0) {
      const dep = queue.shift()!;
      if (deps.has(dep)) continue;
      deps.add(dep);
      for (const next of helperCalls[dep] ?? []) {
        if (!deps.has(next)) queue.push(next);
      }
    }
    out.set(fnName, deps);
  }
  return out;
}

function findFrozenDependencyDrift(
  frozenTransitiveDeps: Map<string, Set<string>>,
  baselineHelpers: Record<string, string>,
  mutatedHelpers: Record<string, string>,
): string | null {
  for (const [candFn, deps] of frozenTransitiveDeps) {
    for (const dep of deps) {
      if (mutatedHelpers[dep] !== baselineHelpers[dep]) {
        return `Frozen candidate universe '${candFn}_universe' depends on helper '${dep}', whose emitted definition changed under this mutation`;
      }
    }
  }
  return null;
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
  const frozenUniverses = Object.keys(baseline.meta.candidateUniverses).length > 0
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
  const ancestor = commonAncestorDir([path.dirname(absSpec), path.dirname(absContracts)]);
  const relSpec = path.relative(ancestor, absSpec);
  const relContracts = path.relative(ancestor, absContracts);

  const sandbox = mkdtempSync(path.join(tmpdir(), "ls-quint-mutate-"));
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

        let mutatedQnt: string;
        try {
          const mutatedRes = emitStrictWithMetadata(mutated, path.basename(absSource), mutEmitOpts);
          const driftError = findFrozenDependencyDrift(
            frozenTransitiveDeps,
            baseline.meta.helperDefinitions,
            mutatedRes.meta.helperDefinitions,
          );
          if (driftError) {
            throw new Error(driftError);
          }
          mutatedQnt = mutatedRes.code;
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

        writeFileSync(sandboxContracts, mutatedQnt);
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
          results.push({
            fn: fn.name,
            clauseIndex: cand.clauseIndex,
            subClauseIndex: cand.subClauseIndex,
            clauseLabel: cand.clauseLabel,
            clausePreview: cand.clausePreview,
            status: "survived",
            durationMs,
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
