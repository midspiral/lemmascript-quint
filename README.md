# `lemmascript-quint`

Satellite package connecting [**LemmaScript**](https://lemmascript.org/) (unbounded Hoare-logic proofs on TypeScript) and [**Quint**](https://quint.sh/) (multi-actor temporal protocol checking & model-based testing (MBT)).

- **Introductory blog post:** [lemmascript-quint: Checking LemmaScript Contracts Against Quint Protocols](https://midspiral.com/blog/lemmascript-quint-checking-lemmascript-contracts-against-quint-protocols/) — motivation, architecture, real bugs caught, and walkthrough across all 4 case studies.
- **Plain-English translation reference:** [TRANSLATION.md](TRANSLATION.md)
- **Zero coupling to LemmaScript internals:** reads LemmaScript’s versioned `lsc info --typed --bodies` JSON contract.

## Features

1. **Strict Quint Contract Emitter (`emit` / `check`):**
   Compiles LemmaScript types (records, string unions, discriminated-union ADTs, `Set`, `Map`), `//@ requires`, `//@ ensures`, integer & `Set`/`Map`-domain quantifiers, definitional helpers, verified structural list folds (sum/count, first-match, repeat, list-map, slice-update), and bounded nondeterministic `<fn>_valid` oracles into `<file>.contracts.qnt`. Fails closed on unsupported constructs and removes stale artifacts on error.
2. **Clause-by-Clause & Sub-Conjunct Contract Adequacy / Mutation Runner (`mutate`) + Symbolic Verification (`verify`):**
   Drops each `//@ ensures` clause one by one (and automatically splits definitional boolean conjunctions like `\result === (A && B && C)` into individual sub-conjunct mutations at the Typed IR level, without touching your source files), regenerates `.contracts.qnt` into an isolated temp workspace, and runs Quint (`--mode=simulate` via `quint run`, or `--mode=verify` via Apalache/TLC `quint verify`) to report which clauses are *killed* by a system invariant vs. *survived*.
3. **Lossless `quint-connect` MBT Harness (`lemmascript-quint/connect`):**
   Shared TypeScript runner for `quint run --mbt --out-itf=...` with exact `bigint` ITF decoding (no `Number` truncation), distinct `Set`/`Map`/`List` handling, canonical state comparison (`canonicalStringify`), and required action-coverage checks.

## Install

Requires Node.js >= 20, [LemmaScript](https://github.com/midspiral/LemmaScript) >= 0.6.18, and the [Quint](https://quint-lang.org/) CLI on `PATH`:

```sh
npm install --save-dev lemmascript lemmascript-quint
```

Or install globally:

```sh
npm install -g lemmascript lemmascript-quint
```

## Scalar selector compatibility

Use Dafny 4.11.0 on `PATH` for automatic uniqueness checks. A bounded integer contract exports a scalar selector only when the emitter has an exact definition, a supported body translation or a uniqueness proof. The proof runs separately from source verification.

If a generated caller needs a scalar and only a set is available, strict emission reports the call. Use `--include=fn` to emit the callee alone and inspect `emitted.unproven` in the manifest. Use `nondet x = fn_valid(...).oneOf()` in a Quint action when multiple answers are intentional. Check the set is nonempty as a separate property. For a deterministic operation, supply a defining equality or make its uniqueness provable. See [translation and migration](TRANSLATION.md#scalar-selectors-and-relational-calls).

## CLI Usage

```sh
# Emit <file>.contracts.qnt strictly from a LemmaScript-annotated TypeScript file
lemmascript-quint emit src/core.ts

# Emit and run `quint typecheck` (deletes stale output on failure)
lemmascript-quint check src/core.ts --manifest=artifacts/contracts.manifest.json

# Challenge every //@ ensures clause against a Quint system invariant
lemmascript-quint mutate src/core.ts \
  --spec=specs/folio.qnt \
  --invariant=Safety \
  --fn=mergeCell \
  --max-samples=200 \
  --seed=0xf0110

# Exhaustively verify a finite Quint module with TLC or Apalache
lemmascript-quint verify specs/runoff.qnt \
  --main=runoff_exhaustive \
  --invariant=RunoffSafety \
  --verifier=tlc
```

## Library Usage (`quint-connect` MBT)

```ts
import { runQuintMBT } from "lemmascript-quint/connect";

const report = await runQuintMBT({
  spec: "specs/quintet.qnt",
  nTraces: 60,
  maxSteps: 30,
  invariant: "SafetyInv",
  requiredActions: ["requestHold", "confirmHold", "cancelHold", "tick", "sweepExpired"],
  createDriver: () => /* your TypeScript runtime driver */,
  extractSpecState: (decoded) => /* project decoded ITF state */,
});
```

## Case Studies

Four full case studies are verified continuously against `lemmascript-quint` in CI:

| App | Live Demo | Domain | Verification Highlights |
|---|---|---|---|
| [**Quintet**](https://github.com/midspiral/quintet-lemmascript) | [Live App](https://midspiral.github.io/quintet-lemmascript/) | Contiguous seat holds & FIFO waitlist | 41 Dafny VCs, slice-update & repeat folds, 1,860-step MBT |
| [**Folio**](https://github.com/midspiral/folio-lemmascript) | [folio.lemmascript.app](https://folio.lemmascript.app/) | Offline-first CRDT checklist (Cloudflare Workers + DO) | 40 Dafny VCs, record spreads, 128-bit `bigint` MBT + real async `Sync` MBT (1,560 steps) + negative controls |
| [**Baton**](https://github.com/midspiral/baton-lemmascript) | [Live App](https://midspiral.github.io/baton-lemmascript/) | Lease-based job queue with monotonic fencing tokens | 40 Dafny VCs, structural list-map (`reclaimExpired`), sub-conjunct mutation on `canAcceptToken`, 1,860-step async MBT |
| [**Runoff**](https://github.com/midspiral/runoff-lemmascript) | [runoff.lemmascript.app](https://runoff.lemmascript.app/) | Ranked-choice Instant-Runoff polls (Cloudflare Workers + DO) | 47 Dafny VCs, `Set`/4-variant ADT lowering, **exhaustive TLC proof** (20,561 transitions / 1,539 states), 1,560-step MBT |

## Requirements

- Node.js >= 20
- `lemmascript` >= 0.6.18 (with `lsc info --typed --bodies`; set `LEMMASCRIPT=/path/to/LemmaScript` or use a sibling `../LemmaScript` checkout during local dev)
- `quint` CLI on `PATH` for `check`, `verify`, `mutate`, and `runQuintMBT`

