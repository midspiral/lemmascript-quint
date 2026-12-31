# `lemmascript-quint`

Satellite package connecting [**LemmaScript**](https://lemmascript.org/) (unbounded Hoare-logic proofs on TypeScript) and [**Quint**](https://quint.sh/) (multi-actor temporal protocol checking & model-based testing (MBT)).

- **Introductory blog post:** [lemmascript-quint: Checking LemmaScript Contracts Against Quint Protocols](https://midspiral.com/blog/lemmascript-quint-checking-lemmascript-contracts-against-quint-protocols/) — motivation, architecture, real bugs caught, and walkthrough across all 4 case studies.
- **Plain-English translation reference:** [TRANSLATION.md](TRANSLATION.md)
- **0.2.0 translation semantics design:** [DESIGN_TRANSLATION.md](DESIGN_TRANSLATION.md)
- **Hygienic binding IR design:** [DESIGN_BINDING.md](DESIGN_BINDING.md)
- **Definedness & enumeration design:** [DESIGN_DEFINEDNESS.md](DESIGN_DEFINEDNESS.md)
- **Zero coupling to LemmaScript internals:** reads LemmaScript’s versioned `lsc info --typed --bodies` JSON contract.

## Features

1. **Strict Quint Contract Emitter (`emit` / `check`):**
   Compiles LemmaScript types (records, string unions, discriminated-union ADTs, `Set`, `Map`), `//@ requires`, `//@ ensures`, integer & `Set`/`Map`-domain quantifiers, definitional helpers, verified structural list folds (sum/count, first-match, repeat, list-map, slice-update), bounded nondeterministic `<fn>_valid` oracles, explicit `model_<fn>` interpretation parameters for abstract or unlowered pure calls, and opt-in flat-record candidate generators (`--candidates=<fn1,fn2>` → `<fn>_universe` / `<fn>_candidates`) into `<file>.contracts.qnt`. Fails closed on unsupported constructs and removes stale artifacts on error.
2. **Clause-by-Clause & Sub-Conjunct Contract Adequacy / Mutation Runner (`mutate`) + Symbolic Verification (`verify`):**
   Drops each `//@ ensures` clause one by one (and automatically splits definitional boolean conjunctions like `\result === (A && B && C)` into individual sub-conjunct mutations at the Typed IR level, without touching your source files), regenerates `.contracts.qnt` into an isolated temp workspace (freezing `--candidates` trial universes from the original contract), and runs Quint (`--mode=simulate` via `quint run`, or `--mode=verify` via Apalache/TLC `quint verify`) to report which clauses are *killed* by a system invariant vs. *survived*. Pass `--explain` to re-run surviving Boolean `_valid` mutations in a separate sandbox and report concrete inputs where the mutated contract allows different answers than the original (or report when no differing call was seen, or when probing is unavailable for that helper).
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

## CLI Usage

Examples are drawn from the [case studies](#case-studies) (Folio and Runoff):

```sh
# Emit <file>.contracts.qnt strictly from a LemmaScript-annotated TypeScript file
lemmascript-quint emit src/core.ts

# Emit and run `quint typecheck` (deletes stale output on failure)
mkdir -p artifacts && lemmascript-quint check src/core.ts --manifest=artifacts/contracts.manifest.json

# Folio: opt-in flat-record candidate generation (emits mergeCell_universe and mergeCell_candidates)
lemmascript-quint check src/core.ts --candidates=mergeCell

# Folio: challenge every //@ ensures clause against Safety
# (pass the same --candidates list used when generating .contracts.qnt)
lemmascript-quint mutate src/core.ts \
  --candidates=mergeCell \
  --spec=specs/folio.qnt \
  --invariant=Safety \
  --fn=mergeCell \
  --max-samples=80 \
  --max-steps=25 \
  --seed=0xf0110

# Runoff: explain surviving Boolean _valid mutations with concrete differing inputs
lemmascript-quint mutate src/tally.ts \
  --spec=specs/runoff.qnt \
  --main=runoff \
  --invariant=RunoffSafety \
  --fn=canAcceptBallot \
  --max-samples=200 \
  --max-steps=25 \
  --seed=0x42 \
  --explain

# Runoff: exhaustively verify a finite Quint module with TLC or Apalache
lemmascript-quint verify specs/runoff.qnt \
  --main=runoff_exhaustive \
  --invariant=RunoffSafety \
  --verifier=tlc
```

When a Boolean `_valid` mutation survives (for example, `canAcceptBallot[0.3]` in Runoff with widened inputs before adding `NonemptyRankingsInv`), `--explain` prints the first differing call observed within the simulation budget:

```text
  [survived       ] canAcceptBallot[0.3]  drop conjunct (ranking.length > 0)
    Probed helper        canAcceptBallot_valid
    Evaluated arguments  ("open", "open", "v1", "", [], Set("A", "B", "C"))
    Original answers     Set(false)
    Mutated answers      Set(true)
    RunoffSafety         no violation found within the simulation budget
```

With `NonemptyRankingsInv` conjoined into `RunoffSafety`, all five `canAcceptBallot` mutations are killed.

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

Ten additional case studies — [**Raft**](https://github.com/midspiral/raft-lemmascript), [**Cordis**](https://github.com/midspiral/cordis-lemmascript), [**Theseus**](https://github.com/midspiral/theseus-lemmascript), [**Chord**](https://github.com/midspiral/chord-lemmascript), [**Chord Harness**](https://github.com/midspiral/chord-harness-lemmascript), [**CharmDec**](https://github.com/CHARM-BDF/charmdec), [**Waymark**](https://github.com/metareflection/waymark), [**Fugue**](https://github.com/midspiral/fugue-lemmascript), [**Continuo**](https://github.com/midspiral/continuo-lemmascript), and [**Chorus**](https://github.com/midspiral/chorus-lemmascript) — can be checked on demand via [`.github/workflows/case-studies-extra.yml`](.github/workflows/case-studies-extra.yml) (`gh workflow run case-studies-extra.yml`, with optional `-f ref=...`, `-f ls_ref=...`, `-f repo=...`, `-f run_mutate=true`, and `-f run_tlc=true`).

## Requirements

- Node.js >= 20
- `lemmascript` >= 0.6.18 (with `lsc info --typed --bodies`; set `LEMMASCRIPT=/path/to/LemmaScript` or use a sibling `../LemmaScript` checkout during local dev)
- `quint` CLI on `PATH` for `check`, `verify`, `mutate`, and `runQuintMBT`

