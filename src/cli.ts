#!/usr/bin/env node
/**
 * lemmascript-quint CLI
 *
 * Subcommands:
 *   lemmascript-quint emit <file.ts> [flags]
 *   lemmascript-quint check <file.ts> [flags]
 *   lemmascript-quint mutate <file.ts> --spec=<spec.qnt> --invariant=<Inv> [flags]
 */

import { execFileSync } from "node:child_process";
import { existsSync, readFileSync, realpathSync, unlinkSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { emitQuint, QuintEmitError } from "./emit.js";
import { mutateContracts } from "./mutate.js";
import { loadTypedInfo } from "./typed-info.js";

function readPackageVersion(): string {
  try {
    const pkgPath = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../package.json");
    const parsed = JSON.parse(readFileSync(pkgPath, "utf8")) as { version?: string };
    return parsed.version ?? "0.0.0";
  } catch {
    return "0.0.0";
  }
}

function usage(exitCode = 1): never {
  const log = exitCode === 0 ? console.log : console.error;
  log("Usage:");
  log("  lemmascript-quint emit <file.ts> [--out=<path>] [--module=<name>] [--include=a,b] [--candidates=a,b] [--allow-omitted] [--no-bodies] [--manifest=<path>] [--lsc=<path>]");
  log("  lemmascript-quint check <file.ts> [same flags as emit]   (emit + quint typecheck)");
  log("  lemmascript-quint verify <spec.qnt> --invariant=<Inv> [--main=<mod>] [--max-steps=10] [--verifier=apalache|tlc] [--out-itf=<path>]");
  log("  lemmascript-quint mutate <file.ts> --spec=<spec.qnt> --invariant=<Inv> [--main=<mod>] [--include=a,b] [--candidates=a,b] [--fn=a,b] [--mode=simulate|verify] [--verifier=apalache|tlc] [--max-samples=200] [--max-steps=30] [--seed=0x42] [--explain] [--json] [--lsc=<path>]");
  log("  lemmascript-quint --version | --help");
  process.exit(exitCode);
}

function getFlagValue(args: string[], prefix: string): string | undefined {
  const idx = args.findIndex(a => a.startsWith(prefix));
  if (idx < 0) return undefined;
  const val = args[idx].slice(prefix.length);
  args.splice(idx, 1);
  return val;
}

function hasFlag(args: string[], name: string): boolean {
  const idx = args.indexOf(name);
  if (idx < 0) return false;
  args.splice(idx, 1);
  return true;
}

function parseCsvFlag(raw: string | undefined, flagName: string): string[] | undefined {
  if (raw === undefined) return undefined;
  const values = raw.split(",").map(s => s.trim()).filter(Boolean);
  if (values.length === 0) {
    console.error(`${flagName} requires at least one function name`);
    process.exit(1);
  }
  return values;
}

function runQuintOrExit(quintArgs: string[], onFailure?: () => void): void {
  try {
    execFileSync("quint", quintArgs, { stdio: "inherit" });
  } catch (err) {
    onFailure?.();
    if ((err as NodeJS.ErrnoException)?.code === "ENOENT") {
      console.error("Error: `quint` CLI not found on PATH. Install it with: npm install -g @informalsystems/quint");
    }
    process.exit(1);
  }
}

export function runCli(argv: string[]): void {
  const args = [...argv];
  const cmd = args.shift();
  if (!cmd) usage(1);
  if (cmd === "-h" || cmd === "--help") usage(0);
  if (cmd === "-v" || cmd === "--version") {
    console.log(readPackageVersion());
    return;
  }

  const lscPath = getFlagValue(args, "--lsc=");

  if (cmd === "emit" || cmd === "check") {
    const outOverride = getFlagValue(args, "--out=");
    const moduleName = getFlagValue(args, "--module=");
    const includeRaw = getFlagValue(args, "--include=");
    const candidatesRaw = getFlagValue(args, "--candidates=");
    const manifestPath = getFlagValue(args, "--manifest=");
    const configPath = getFlagValue(args, "--config=");
    const allowOmitted = hasFlag(args, "--allow-omitted");
    const noBodies = hasFlag(args, "--no-bodies");

    const stray = args.find(a => a.startsWith("-"));
    if (stray) {
      console.error(`Unknown flag: ${stray}`);
      process.exit(1);
    }
    const filePath = args[0];
    if (!filePath) usage();

    const absPath = path.resolve(filePath);
    const dir = path.dirname(absPath);
    const base = path.basename(absPath, ".ts");
    const qntPath = outOverride ? path.resolve(outOverride) : path.join(dir, `${base}.contracts.qnt`);

    const typed = loadTypedInfo(absPath, { lscPath, bodies: !noBodies, configPath });
    const include = includeRaw ? includeRaw.split(",").map(s => s.trim()).filter(Boolean) : undefined;
    const candidates = parseCsvFlag(candidatesRaw, "--candidates");
    const res = emitQuint(typed, path.basename(absPath), {
      moduleName,
      strict: !allowOmitted,
      include,
      candidates,
    });

    if (!allowOmitted && res.diagnostics.some(d => d.severity === "error")) {
      if (existsSync(qntPath)) unlinkSync(qntPath);
      console.error(new QuintEmitError(path.basename(absPath), res.diagnostics).message);
      process.exit(1);
    }

    writeFileSync(qntPath, res.code);
    console.log(`Generated: ${qntPath}`);

    if (manifestPath) {
      const manifest = {
        source: absPath,
        lemmascript: typed.lemmascript ?? null,
        moduleName: res.moduleName,
        emitted: res.emitted,
        diagnostics: res.diagnostics,
      };
      writeFileSync(path.resolve(manifestPath), JSON.stringify(manifest, null, 2) + "\n");
      console.log(`Manifest:  ${path.resolve(manifestPath)}`);
    }

    if (cmd === "check") {
      console.log("Running quint typecheck...");
      runQuintOrExit(["typecheck", qntPath], () => {
        if (existsSync(qntPath)) unlinkSync(qntPath);
      });
    }
    return;
  }

  if (cmd === "verify") {
    const invariant = getFlagValue(args, "--invariant=");
    const main = getFlagValue(args, "--main=");
    const maxStepsRaw = getFlagValue(args, "--max-steps=");
    const verifier = getFlagValue(args, "--verifier=") || "apalache";
    const outItf = getFlagValue(args, "--out-itf=");

    const stray = args.find(a => a.startsWith("-"));
    if (stray) {
      console.error(`Unknown flag: ${stray}`);
      process.exit(1);
    }
    const specPath = args[0];
    if (!specPath || !invariant) usage();
    if (verifier !== "apalache" && verifier !== "tlc") {
      console.error(`Invalid --verifier=${verifier}; expected 'apalache' or 'tlc'`);
      process.exit(1);
    }

    const absSpec = path.resolve(specPath);
    const vArgs = [
      "verify",
      absSpec,
      "--backend", verifier,
      "--invariant", invariant,
      "--max-steps", maxStepsRaw || "10",
    ];
    if (main) vArgs.push("--main", main);
    if (outItf) vArgs.push("--out-itf", path.resolve(outItf));

    runQuintOrExit(["typecheck", absSpec]);
    runQuintOrExit(vArgs);
    return;
  }

  if (cmd === "mutate") {
    const specPath = getFlagValue(args, "--spec=");
    const invariant = getFlagValue(args, "--invariant=");
    const main = getFlagValue(args, "--main=");
    const contractsPath = getFlagValue(args, "--contracts=");
    const includeRaw = getFlagValue(args, "--include=");
    const candidatesRaw = getFlagValue(args, "--candidates=");
    const fnRaw = getFlagValue(args, "--fn=");
    const modeRaw = getFlagValue(args, "--mode=");
    const verifierRaw = getFlagValue(args, "--verifier=");
    const maxSamplesRaw = getFlagValue(args, "--max-samples=");
    const maxStepsRaw = getFlagValue(args, "--max-steps=");
    const seed = getFlagValue(args, "--seed=");
    const explain = hasFlag(args, "--explain");
    const jsonOut = hasFlag(args, "--json");

    const stray = args.find(a => a.startsWith("-"));
    if (stray) {
      console.error(`Unknown flag: ${stray}`);
      process.exit(1);
    }
    const filePath = args[0];
    if (!filePath || !specPath || !invariant) usage();

    const mode = modeRaw === "verify" ? "verify" : "simulate";
    const verifier = verifierRaw === "tlc" ? "tlc" : "apalache";
    const candidates = parseCsvFlag(candidatesRaw, "--candidates");

    let report;
    try {
      report = mutateContracts({
        sourcePath: filePath,
        specPath,
        invariant,
        main,
        contractsPath,
        include: includeRaw ? includeRaw.split(",").map(s => s.trim()).filter(Boolean) : undefined,
        candidates,
        functions: fnRaw ? fnRaw.split(",").map(s => s.trim()).filter(Boolean) : undefined,
        mode,
        verifier,
        maxSamples: maxSamplesRaw ? Number(maxSamplesRaw) : undefined,
        maxSteps: maxStepsRaw ? Number(maxStepsRaw) : undefined,
        seed,
        explain,
        lscPath,
      });
    } catch (err) {
      if (err instanceof QuintEmitError) {
        console.error(err.message);
        process.exit(1);
      }
      throw err;
    }

    if (jsonOut) {
      console.log(JSON.stringify(report, null, 2));
    } else {
      if (!report.baselineOk) {
        console.error(`Baseline check failed for ${specPath} (invariant=${invariant}):\n${report.baselineError}`);
        process.exit(1);
      }
      console.log(`Contract mutation report (${path.basename(report.sourceFile)} vs ${path.basename(report.specFile)} / ${report.invariant}):`);
      for (const r of report.results) {
        const tag = r.status.padEnd(15);
        const label = r.clauseLabel ?? `${r.fn}[${r.clauseIndex}]`;
        const extra = r.counterexampleSteps
          ? ` (${r.counterexampleSteps}-state counterexample)`
          : r.detail && (r.status === "emit-error" || r.status === "typecheck-error" || r.status === "runtime-error")
            ? ` — ${firstErrorLine(r.detail)}`
            : "";
        console.log(`  [${tag}] ${label}  ${r.clausePreview}${extra}  (${r.durationMs}ms)`);
        if (r.explanation) {
          if (r.explanation.kind === "difference") {
            const alignedArgs = r.explanation.witness.args.replace(/\n/g, "\n                         ");
            console.log(`    Probed helper        ${r.explanation.helper}`);
            console.log(`    Evaluated arguments  ${alignedArgs}`);
            console.log(`    Original answers     ${r.explanation.witness.originalSet}`);
            console.log(`    Mutated answers      ${r.explanation.witness.mutatedSet}`);
            console.log(`    ${report.invariant.padEnd(20)} no violation found within the simulation budget`);
          } else if (r.explanation.kind === "none-observed") {
            console.log(`    Explanation          ${r.explanation.reason}`);
          } else {
            console.log(`    Explanation          unavailable — ${r.explanation.reason}`);
          }
        }
      }
      const s = report.summary;
      console.log(
        `Summary: ${s.total} clauses tested — ${s.killed} killed, ${s.survived} survived, ${s.emitError} emit-error, ${s.typecheckError} typecheck-error, ${s.runtimeError} runtime-error`,
      );
    }
    if (!report.baselineOk) process.exit(1);
    return;
  }

  console.error(`Unknown command: ${cmd}`);
  usage();
}

function firstErrorLine(detail: string): string {
  const lines = detail
    .split(/\r?\n/)
    .map(l => l.trim())
    .filter(Boolean);
  const preferred = lines.find(l => /(?:^error:|Error\b|QNT\d+)/i.test(l)) ?? lines[0] ?? "";
  return preferred.length > 120 ? preferred.slice(0, 117) + "..." : preferred;
}

function isMainModule(): boolean {
  if (!process.argv[1]) return false;
  const selfPath = fileURLToPath(import.meta.url);
  try {
    return realpathSync(process.argv[1]) === realpathSync(selfPath);
  } catch {
    return path.resolve(process.argv[1]) === selfPath;
  }
}

if (isMainModule()) {
  runCli(process.argv.slice(2));
}
