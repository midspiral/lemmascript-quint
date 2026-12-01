# Introducing `lemmascript-quint`: Closing the Loop Between Unbounded Proofs and Multi-Actor Systems

*A standalone satellite toolkit connecting **[LemmaScript](https://github.com/midspiral/LemmaScript)** and **[Quint](https://quint-lang.org/)** — contract emission, automated contract-adequacy mutation testing, exhaustive model checking, and lossless model-based testing (MBT), stress-tested across four real TypeScript applications.*

---

## Why a bridge — and why a satellite package?

When you build real concurrent or distributed TypeScript apps with formal methods, two complementary proof obligations show up almost immediately:

1. **Single-call correctness for all inputs (LemmaScript → Dafny / Lean):** does `mergeCell`, `pickNextReady`, `findContiguous`, or `ballotConservation` satisfy its `//@` contracts for *every* array length $N \ge 0$?
2. **Whole-system behavior over time (Quint → simulation / TLC):** when multiple users, clocks, background sweepers, WebSockets, offline tabs, and zombie workers interleave arbitrarily, do those contracts actually sustain end-to-end invariants — and does the real runtime shell obey the protocol?

In our first experiment ([**Quintet**](https://github.com/midspiral/quintet-lemmascript) — see [Quintet’s BLOG.md](https://github.com/midspiral/quintet-lemmascript/blob/main/BLOG.md)), we prototyped a `--backend=quint` emitter inside a branch of LemmaScript and wrote a 100-line trace replayer by hand. It proved the core idea worked: **compiling LemmaScript `//@` contracts into Quint nondeterministic oracles lets Quint check whether your LemmaScript contracts are strong enough for the system**, catching a deleted postcondition in 10 milliseconds.

Then we built three more very different applications — an offline-first CRDT checklist on Cloudflare Workers ([**Folio**](https://github.com/midspiral/folio-lemmascript)), a lease-based job queue with monotonic fencing tokens ([**Baton**](https://github.com/midspiral/baton-lemmascript)), and a live Instant-Runoff Voting group poll app on Cloudflare Workers ([**Runoff**](https://github.com/midspiral/runoff-lemmascript)).

Building all four made two things clear:

1. **Quint tooling should not live inside LemmaScript’s compiler core.** Keeping LemmaScript lean meant adding just one small, general-purpose flag to `LemmaScript/main` (`lsc info --typed --bodies`, returning LemmaScript’s resolved Typed IR JSON at `schema: 1`) and moving all Quint-specific work into a standalone package: **[`lemmascript-quint`](https://github.com/midspiral/lemmascript-quint)**.
2. **Every real app needed the same three pieces of infrastructure** — strict contract emission, automated contract-adequacy mutation testing, and lossless async model-based testing — and each app exposed subtle edge cases that made the shared toolkit dramatically stronger.

---

## What `lemmascript-quint` provides

```
  Verified TypeScript (src/*.ts with //@ specs)
       │
       ├──► lsc check --backend=dafny ──► Unbounded single-call proof (∀ N ≥ 0)
       │
       └──► lsc info --typed --bodies (schema: 1 JSON)
                 │
                 ▼
         lemmascript-quint
           ├── emit / check  ──► src/*.contracts.qnt (types, folds, *_ensures, *_valid oracles)
           ├── verify        ──► Exhaustive model checking (TLC / Apalache)
           ├── mutate        ──► Clause & sub-conjunct contract-adequacy testing
           └── /connect      ──► Lossless async MBT (Quint --mbt ITF traces → real TS runtime)
```

### 1. Strict Quint contract emitter (`emit` / `check`)

Quint (like TLA+) intentionally forbids general recursion and mutable loops. Rather than trying to transpile arbitrary TypeScript bodies, `lemmascript-quint` exports what Quint actually needs from LemmaScript’s resolved Typed IR (documented in plain English in [TRANSLATION.md](TRANSLATION.md)):

- **Types:** records, string literal unions, `Set<T>`, `Map<K, V>`, tuples, and discriminated-union ADTs (complete with generated tag predicates like `RoundOutcome_is_winner` and total field projections like `RoundOutcome_candidate`).
- **Preconditions & postconditions:** `<fn>_requires` and `<fn>_ensures`, lowering `0 <= i && i < xs.length` to `xs.indices()`, `Set`/`Map`-domain quantifiers (`forall(k, k in s ==> P)` → `s.forall(k => P)`), record spreads (`{ ...c, text }`), `<==>`, and `in` / `.has()` / `.get()` / `.includes()`.
- **Verified structural folds (only 5 sound schemas):** list-sum/count, first-match scan, repeat-list, structural list-map, and index-range slice update — plus definitional contracts (`//@ ensures \result === E`). Anything else fails closed with a structured diagnostic and deletes any stale `.contracts.qnt` artifact so CI can never validate against outdated contracts.
- **Bounded nondeterministic contract oracles (`<fn>_valid`):** for boolean and bounded-integer returns, emits the set of *all* return values permitted by your `//@ ensures`. Your Quint actions choose from `<fn>_valid(...).oneOf()`, never duplicating search or scheduling logic by hand.

To make sure the emitter itself never silently drifts from JavaScript semantics, `lemmascript-quint` includes a **differential translation test suite** ([`test/differential.test.ts`](test/differential.test.ts)) that compiles TypeScript constructs through `lsc info --typed --bodies` → `emitQuintFile` → `quint test` and asserts bit-for-bit agreement with JS runtime evaluation.

### 2. Clause-by-clause and sub-conjunct mutation testing (`mutate`)

In Quintet and Folio we originally ran a hand-scripted "weak contract" experiment: comment out one `//@ ensures` clause, confirm Dafny still passes, and watch Quint find a counterexample.

`lemmascript-quint mutate` automates that across every `//@ ensures` clause of any function at the Typed IR level (without modifying your source files):

```sh
lemmascript-quint mutate src/queue.ts \
  --spec=specs/baton.qnt \
  --main=baton \
  --invariant=SafetyInv \
  --fn=pickNextReady,findByKey,canAcceptToken
```

Dogfooding `mutate` on Baton immediately uncovered an important subtlety: **definitional boolean guards** like:

```ts
export function canAcceptToken(j: Job, worker: string, token: number, now: number): boolean {
  //@ ensures \result === (j.status === "leased" && j.worker === worker && j.token === token && now < j.leaseUntil)
  return j.status === "leased" && j.worker === worker && j.token === token && now < j.leaseUntil;
}
```

Deleting the entire single `ensures` clause removes the pure helper `canAcceptToken` needed downstream (`emit-error`). So `mutate` automatically splits definitional `\result === (A && B && ...)` clauses into **individual sub-conjunct mutations** (`canAcceptToken[0.0]` through `canAcceptToken[0.3]`):

```text
  [survived] canAcceptToken[0.0]  drop conjunct (j.status === "leased")
  [survived] canAcceptToken[0.1]  drop conjunct (j.worker === worker)
  [survived] canAcceptToken[0.2]  drop conjunct (j.token === token)
  [killed  ] canAcceptToken[0.3]  drop conjunct (now < j.leaseUntil) (17-state counterexample)
```

Every `survived` result turned out to be an informative architectural truth rather than noise: `j.status === "leased"` is masked because every non-leased transition resets `leaseUntil = 0` (`now < 0` is already false), and `j.worker === worker` is masked because strictly monotonic `nextToken` makes every token globally unique across workers.

### 3. Lossless async model-based testing (`lemmascript-quint/connect`) & exhaustive checking (`verify`)

`lemmascript-quint/connect` wraps `quint run --mbt --out-itf=...` into a typed, reusable TypeScript runner (`runQuintMBT`) with:

- **Exact `bigint`, `Set`, `Map`, and tuple ITF decoding** — no silent 53-bit `Number` truncation (essential for Folio’s 128-bit actor identities!).
- **Async step drivers** (`async step(...)` and `async getState()`) so traces can drive real IndexedDB, WebSocket, and async transactional store code directly.
- **Canonical state diffing (`canonicalStringify`)** and **required action-coverage checks** so a trace suite cannot pass trivially by missing rare actions like `reclaim`, `rotateAccess`, or `reopenPoll`.

And `lemmascript-quint verify` wraps `quint verify` (`--verifier=tlc` or `--verifier=apalache`) for exhaustive bounded verification when simulation isn’t enough.

---

## Four case studies, four different stress tests

Every push to `lemmascript-quint` runs CI against all four downstream repositories:

| Case Study | Live App | Domain | Unbounded Core (Dafny) | Quint / Exhaustive / MBT | What it proved & uncovered |
|---|---|---|---|---|---|
| [**Quintet**](https://github.com/midspiral/quintet-lemmascript) | [Live Demo](https://midspiral.github.io/quintet-lemmascript/) | Contiguous seat holds & FIFO waitlist | 41 VCs, 0 errors | Abstract + concrete parameterized modules; 2,000 traces; 1,860-step MBT | Established the assume–guarantee contract-oracle pattern; deleting `findContiguous` completeness fails in 10 ms. |
| [**Folio**](https://github.com/midspiral/folio-lemmascript) | [folio.lemmascript.app](https://folio.lemmascript.app/) | Offline-first CRDT checklist (Cloudflare Workers + SQLite DO + IndexedDB) | 40 VCs, 0 errors (record spreads) | 400 CRDT traces + 1,000 async sync/revocation traces; 1,860-step CRDT MBT + **1,560-step real async `Sync` MBT** | **Caught a real async TOCTOU crash in production `Sync.send()`** on the very first async MBT run; negative controls reproduce stuck-`"saving"` and late-import clobber bugs; widening `candidates` raised `mergeCell` mutation kills from 1/8 → 5/8. |
| [**Baton**](https://github.com/midspiral/baton-lemmascript) | [Live Demo](https://midspiral.github.io/baton-lemmascript/) | Lease-based job queue with monotonic fencing tokens & step-by-step playbooks | 40 VCs, 0 errors | 1,000 traces + 4 witnesses; 1,860-step async `JobBroker` MBT | Exercised structural list-map (`reclaimExpired`); motivated **sub-conjunct mutation** via `canAcceptToken`. |
| [**Runoff**](https://github.com/midspiral/runoff-lemmascript) | [runoff.lemmascript.app](https://runoff.lemmascript.app/) | Live Instant-Runoff Voting group polls (Cloudflare Workers + SQLite DO) | 47 VCs, 0 errors (`ReadonlySet`, 4-variant `RoundOutcome` ADT) | 1,000 traces + **100% exhaustive TLC proof (20,561 transitions / 1,539 states in 1.16 s)**; 1,560-step MBT | Exercised `Set`/ADT lowering, first-match fold (`firstActiveChoice`), `xs.indices()`, and exhaustive TLC checking alongside real Miniflare Worker + DO tests. |

---

## A real production bug caught by async MBT (Folio’s `Sync.send()`)

The best moment of building this suite wasn’t a synthetic demo — it was running our brand-new async MBT spec ([`specs/folio-sync.qnt`](https://github.com/midspiral/folio-lemmascript/blob/main/specs/folio-sync.qnt)) against Folio’s **existing, passing production `src/sync.ts`** for the very first time.

Previously, `Sync` had passing unit tests and a Miniflare integration test. Its `send()` method looked completely innocent:

```ts
private async send() {
  if (!this.ready || this.ws?.readyState !== WebSocket.OPEN || this.stopped) return;
  const list = await store.load(this.id);
  if (list?.dirty && !list.revoked) {
    this.status("saving");
    this.ws.send(encode({ type: "sync", cells: list.cells })); // <-- crash!
  }
}
```

On the very first MBT run, Quint generated an interleaving where a local edit triggered `send()`, and while `await store.load(this.id)` was yielding to IndexedDB, access rotation closed the WebSocket (`onclose(4003)` set `this.ws = undefined; this.ready = false`). When `store.load` resolved one microtask later, `this.ws.send(...)` threw an unhandled `TypeError: Cannot read properties of undefined (reading 'send')`!

Re-checking `!this.ready || this.ws?.readyState !== this.deps.wsOpenState || this.stopped` after the `await` fixed a real production race — and then all **60 traces / 1,560 async steps** passed with zero mismatches against real `Sync` + `storage.ts` (`fake-indexeddb`).

---

## Honest engineering notes & boundaries

Building four case studies kept us honest about where the tools shine and where manual care still matters:

- **Finite candidate domains can mask mutations:** For structured record returns like Folio’s `mergeCell`, the Quint protocol supplies a finite candidate universe filtered by `mergeCell_ensures`. Hardcoding `id: a.id` or bundling fields in that universe will mask omitted postconditions — mutation testing (`mutate`) is what makes those blind spots visible.
- **Apalache vs. TLC:** Emitting `xs.indices()` for `0 <= i && i < xs.length` avoids Apalache’s constant-range restriction on array scans, but leftmost-uniqueness contracts with symbolic upper bounds (`0.to(res - 1)`) still hit Apalache’s range limitation. **TLC (`--verifier=tlc`)** handles them natively and exhaustively checked Runoff’s entire finite state graph (20,561 transitions) in 1.16 seconds.
- **Explicit trust boundaries:** LemmaScript proves pure single-call logic for all $N$; Quint/TLC proves protocol safety on bounded multi-actor instances; `lemmascript-quint/connect` checks runtime conformance empirically over generated traces. Browser rendering, Cloudflare SQLite durability, network transport, and capability-URL secrecy remain outside the deductive proof (and are covered by integration tests).

---

## Try it yourself

With Node.js >= 20, [LemmaScript](https://github.com/midspiral/LemmaScript) (`main`), and Quint `0.32.0`:

```sh
# 1. Emit & typecheck Quint contracts from a LemmaScript-verified TS file
lemmascript-quint check src/tally.ts

# 2. Challenge every //@ ensures clause (and definitional sub-conjunct)
lemmascript-quint mutate src/tally.ts \
  --spec=specs/runoff.qnt --main=runoff --invariant=RunoffSafety

# 3. Run exhaustive TLC verification on a finite protocol module
lemmascript-quint verify specs/runoff.qnt \
  --main=runoff_exhaustive --invariant=RunoffSafety --verifier=tlc
```

- Plain-English translation specification: [TRANSLATION.md](TRANSLATION.md)
- Case studies: [Quintet](https://github.com/midspiral/quintet-lemmascript) · [Folio](https://github.com/midspiral/folio-lemmascript) · [Baton](https://github.com/midspiral/baton-lemmascript) · [Runoff](https://github.com/midspiral/runoff-lemmascript)
