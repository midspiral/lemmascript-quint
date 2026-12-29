/**
 * Satellite client for LemmaScript's `lsc info --typed [--bodies]` JSON contract.
 *
 * Keeps `lemmascript-quint` completely decoupled from LemmaScript's internal
 * TypeScript modules: all type, spec, and (optional) body information crosses
 * the versioned `schema: 1` CLI boundary.
 */

import { execFileSync } from "node:child_process";
import { existsSync } from "node:fs";
import { createRequire } from "node:module";
import path from "node:path";
import { fileURLToPath } from "node:url";

// ── Subset of LemmaScript Typed IR JSON (`schema: 1`) ────────

export type Ty =
  | { kind: "bool" }
  | { kind: "nat"; big?: boolean }
  | { kind: "int"; big?: boolean }
  | { kind: "real" }
  | { kind: "string"; values?: string[] }
  | { kind: "void" }
  | { kind: "null" }
  | { kind: "array"; elem: Ty }
  | { kind: "tuple"; elems: Ty[] }
  | { kind: "map"; key: Ty; value: Ty }
  | { kind: "set"; elem: Ty }
  | { kind: "optional"; inner: Ty; absent?: "undefined" | "null"; fromNullish?: true }
  | { kind: "nullish"; inner: Ty }
  | { kind: "user"; name: string }
  | { kind: "fn"; params: Ty[]; result: Ty }
  | { kind: "unknown" };

export interface FieldInfo {
  name: string;
  tsType?: string;
  type?: Ty;
  optional?: boolean;
}

export interface VariantInfo {
  name: string;
  fields: FieldInfo[];
}

export interface TypeDeclInfo {
  name: string;
  kind: "record" | "discriminated-union" | "string-union" | "alias" | "opaque" | string;
  discriminant?: string;
  fields?: FieldInfo[];
  variants?: VariantInfo[];
  values?: string[];
  aliasOfTy?: Ty;
}

export type TExpr =
  | { kind: "var"; name: string; ty: Ty }
  | { kind: "num"; value: number; ty: Ty }
  | { kind: "bigint"; value: string; ty: Ty }
  | { kind: "str"; value: string; ty: Ty }
  | { kind: "bool"; value: boolean; ty: Ty }
  | { kind: "binop"; op: string; left: TExpr; right: TExpr; ty: Ty }
  | { kind: "unop"; op: string; expr: TExpr; ty: Ty }
  | { kind: "call"; fn: TExpr; args: TExpr[]; ty: Ty; builtinId?: string }
  | { kind: "index"; obj: TExpr; idx: TExpr; ty: Ty }
  | { kind: "field"; obj: TExpr; field: string; ty: Ty; isDiscriminant?: boolean; ofVariant?: string }
  | { kind: "record"; spread: TExpr | null; fields: { name: string; value: TExpr }[]; ty: Ty }
  | { kind: "arrayLiteral"; elems: TExpr[]; ty: Ty }
  | { kind: "conditional"; cond: TExpr; then: TExpr; else: TExpr; ty: Ty }
  | { kind: "checkedUnwrap"; expr: TExpr; ty: Ty }
  | { kind: "forall"; var: string; varTy: Ty; body: TExpr; ty: Ty }
  | { kind: "exists"; var: string; varTy: Ty; body: TExpr; ty: Ty }
  | { kind: "havoc"; ty: Ty }
  | { kind: string; ty?: Ty; [k: string]: unknown };

export type TStmt =
  | { kind: "let"; name: string; ty: Ty; mutable: boolean; init: TExpr }
  | { kind: "return"; value: TExpr }
  | { kind: "if"; cond: TExpr; then: TStmt[]; else: TStmt[] }
  | { kind: string; [k: string]: unknown };

export interface TParam {
  name: string;
  ty: Ty;
  tsType?: string;
}

export interface TypedFnInfo {
  name: string;
  exported?: boolean;
  typeParams?: string[];
  params: TParam[];
  returnTy: Ty;
  requires: TExpr[];
  ensures: TExpr[];
  decreases?: TExpr | null;
  contract?: string[];
  isPure?: boolean;
  forcePure?: boolean;
  autohavoc?: boolean;
  bodyKinds?: string[];
  body?: TStmt[];
}

export interface TypedExternInfo {
  qualified: string;
  flat: string;
  typeParams?: string[];
  params: TParam[];
  returnTy: Ty;
  requires: TExpr[];
  ensures: TExpr[];
  impure?: boolean;
}

export interface TypedInfoOutput {
  schema: number;
  lemmascript?: string;
  file: string;
  backendDirective?: string | null;
  options?: Record<string, unknown>;
  typeDecls: TypeDeclInfo[];
  externs?: TypedExternInfo[];
  functions: TypedFnInfo[];
}

// ── Locating and invoking `lsc` ──────────────────────────────

export interface LscInvocation {
  command: string;
  prefixArgs: string[];
}

/**
 * Resolve how to invoke LemmaScript's `lsc` CLI:
 *   1. Explicit path (`options.lscPath`)
 *   2. `LEMMASCRIPT` or `LEMMASCRIPT_ROOT` env var (`<root>/tools/dist/lsc.js`)
 *   3. Installed `lemmascript` in `cwd`'s `node_modules` or peer dependency tree (`lemmascript/tools/dist/lsc.js`)
 *   4. Sibling checkout (`../LemmaScript/tools/dist/lsc.js`)
 *   5. `lsc` on `PATH`
 */
export function resolveLsc(explicitPath?: string, cwd = process.cwd()): LscInvocation {
  if (explicitPath) {
    const resolved = path.resolve(cwd, explicitPath);
    if (resolved.endsWith(".js") || resolved.endsWith(".mjs") || resolved.endsWith(".cjs")) {
      return { command: process.execPath, prefixArgs: [resolved] };
    }
    return { command: resolved, prefixArgs: [] };
  }

  const envRoot = process.env.LEMMASCRIPT || process.env.LEMMASCRIPT_ROOT;
  if (envRoot) {
    const candidate = envRoot.endsWith(".js")
      ? path.resolve(cwd, envRoot)
      : path.resolve(cwd, envRoot, "tools/dist/lsc.js");
    if (existsSync(candidate)) {
      return { command: process.execPath, prefixArgs: [candidate] };
    }
  }

  for (const base of [path.join(cwd, "package.json"), import.meta.url]) {
    try {
      const req = createRequire(base);
      const resolved = req.resolve("lemmascript/tools/dist/lsc.js");
      return { command: process.execPath, prefixArgs: [resolved] };
    } catch {
      // try next resolution root
    }
  }

  const pkgDir = path.dirname(fileURLToPath(import.meta.url));
  for (const candidate of [
    path.resolve(cwd, "LemmaScript/tools/dist/lsc.js"),
    path.resolve(cwd, "../LemmaScript/tools/dist/lsc.js"),
    path.resolve(pkgDir, "../../LemmaScript/tools/dist/lsc.js"),
  ]) {
    if (existsSync(candidate)) {
      return { command: process.execPath, prefixArgs: [candidate] };
    }
  }

  return { command: "lsc", prefixArgs: [] };
}

export interface LoadTypedInfoOptions {
  lscPath?: string;
  /** Request function bodies (`--bodies`) so structural list folds can lower to Quint `foldl`. Defaults to true. */
  bodies?: boolean;
  configPath?: string;
  cwd?: string;
}

export function loadTypedInfo(filePath: string, options: LoadTypedInfoOptions = {}): TypedInfoOutput {
  const cwd = options.cwd ?? process.cwd();
  const inv = resolveLsc(options.lscPath, cwd);
  const args = [...inv.prefixArgs, "info", "--typed"];
  if (options.bodies !== false) args.push("--bodies");
  if (options.configPath) args.push(`--config=${options.configPath}`);
  args.push(path.resolve(cwd, filePath));

  let stdout: string;
  try {
    stdout = execFileSync(inv.command, args, {
      cwd,
      encoding: "utf8",
      maxBuffer: 32 * 1024 * 1024,
      stdio: ["ignore", "pipe", "pipe"],
    });
  } catch (err) {
    const e = err as { stderr?: string; stdout?: string; message?: string };
    const detail = (e.stderr || e.stdout || e.message || String(err)).trim();
    throw new Error(`Failed to run \`lsc info --typed\` on ${filePath}:\n${detail}`);
  }

  const parsed = JSON.parse(stdout) as TypedInfoOutput;
  if (typeof parsed.schema !== "number") {
    throw new Error(`Unexpected \`lsc info --typed\` output for ${filePath}: missing schema field`);
  }
  return parsed;
}
