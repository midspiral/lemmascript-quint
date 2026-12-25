# Bringing Cluecheck into lemmascript-quint

**Proposed additions to [lemmascript-quint 0.1.2](https://github.com/midspiral/lemmascript-quint/tree/bd4c3bb1ba93a6e859caf481af9ed191a2760405).** Both flags are opt-in. Existing output stays unchanged by default.

| Task | Option | Result |
|---|---|---|
| Model a function that returns a record | `check --candidates=mergeCell` | A Quint helper that computes possible results from the contract |
| Understand why a contract change went undetected | `mutate --explain` | An example where the answers differ, if the simulator saw one |

LemmaScript checks a TypeScript function against its contract. Quint checks a protocol using that contract. To see which guarantees matter to the protocol, `mutate` removes a clause or guard and reruns Quint. If the invariant fails, the model detected the mutation. If it passes, the mutation *survived*.

Keep the protocol, input choices and safety rules in the app. Both features live in `lemmascript-quint`. The original Cluecheck realizability checker stays separate.

## 1. Generate candidate results for records

The emitter already supplies `f_valid(args)` for Booleans and certain bounded integers. For records, the app has to propose results to check with `f_ensures(args, result)`.

### How Folio would use it

[Folio](https://github.com/midspiral/folio-lemmascript/tree/766dfbe8204d65d9656d0acfe886397d5b1ef787) merges two offline copies of a checklist item. The text and the completion flag can come from different copies. Simply choosing either input misses valid merges.

From the app root, generate and typecheck `src/core.contracts.qnt`.

```sh
lemmascript-quint check src/core.ts --candidates=mergeCell
```

Replace the handwritten set builder in `specs/folio.qnt`. The existing `core_contracts` import suffices.

```quint
pure def candidates(a: Cell, b: Cell): Set[Cell] =
  mergeCell_candidates(a, b)
```

Keep Folio's nondeterministic choices and `ContractDomain` invariant. It checks preconditions, compatibility and nonempty result sets. An empty set can silently disable an action using `oneOf()`.

```sh
quint typecheck specs/folio.qnt
lemmascript-quint mutate src/core.ts --candidates=mergeCell \
  --spec=specs/folio.qnt --invariant=Safety --fn=mergeCell \
  --max-samples=80 --max-steps=25 --seed=0xf0110
```

Use the same `--candidates` list in both scripts. `mutate` regenerates the module in a sandbox. `--fn` independently selects which contracts to mutate.

### What to implement

In `src/emit.ts`, reuse the typed expression emitter. Generate `mergeCell_universe` and this helper in the same module.

```quint
pure def mergeCell_candidates(a: Cell, b: Cell): Set[Cell] =
  mergeCell_universe(a, b).filter(r => mergeCell_ensures(a, b, r))
```

For the first release, support flat records of Booleans, integers and strings. Require one unconditional `\result.field === expression` per field, with no reference to the result on the right. The expression may contain conditionals and supported pure helpers.

1. Construct one record from those expressions. Include input records of the same type as additional starting points.
2. Keep each starting point and vary one field at a time. Try values from the corresponding input fields. Also try both Booleans, integer zero and the current integer ±1, or the strings `""` and `"__other__"`. Deduplicate with Quint sets.
3. Filter with the full postcondition. Keep preconditions explicit in the caller. Emit no default result or selector.

**Freeze the trial set definition before mutation.** In `src/mutate.ts`, derive `_universe` once from the original contract. Evaluate it on each call's arguments, then filter with the current `_ensures`. Dropping a field clause must leave the alternatives for that field available. Assert identical `_universe` definitions across all eight Folio mutations.

The suffix `_candidates` signals a finite sample. Every result passes the filter. Some combinations of field changes may be missing. An empty set alone cannot establish impossibility.

In `src/cli.ts`, accept comma-separated names on `emit`, `check` and `mutate`. Add `candidates?: string[]` to `QuintEmitOptions` and `MutateContractsOptions`. List generated helpers in the manifest. Fail clearly on an unsupported request, missing dependency or name collision. Preserve existing `_valid` output and ordinary mutation error statuses.

### Acceptance test

Actor 1 writes **Tea** and actor 2 writes **Coffee** to the same item, both at clock 2. Only Tea reaches the server. The server's initial actor is 9. The handwritten model only tries the two input actors, 9 and 1. The generated set also tries 2 because it varies actor 1 by +1.

Pin those choices in a Quint test. With the original contract, both models exclude Tea stamped `(2, 2)`. Drop only the `textActor` postcondition. The generated model can now store Tea under Coffee's stamp. Folio's existing `compatible` check rejects different texts with the same stamp, so `Safety` fails. Check that the correct merge remains available in all four cases.

## 2. Explain a surviving mutation

[Runoff](https://github.com/midspiral/runoff-lemmascript/tree/39947461443cb546bd0d9374683d7b1519644eca) accepts a ballot only if its ranking contains at least one choice. Removing that guard from the contract leaves `RunoffSafety` passing. Did the model ever evaluate a call where the guard mattered?

```sh
lemmascript-quint mutate src/tally.ts --spec=specs/runoff.qnt \
  --main=runoff --invariant=RunoffSafety --fn=canAcceptBallot \
  --max-samples=200 --max-steps=25 --seed=0x42 --explain
```

The generator always submits valid rankings. Expect `survived · no differing call observed`. In the `runoff` module's `step` action, change only the `v` and `r` choices in the `submitVote` branch. Keep the existing `ve` choice.

```quint
nondet v = VOTERS.union(Set("")).oneOf()
nondet r = RANKINGS.union(Set([], ["unknown"])).oneOf()
```

Rerun the command. Look for a report like this one.

```text
canAcceptBallot[0.3]  survived    removed ranking.length > 0
Evaluated arguments  ("open", "open", "v1", "", [], Set("A", "B", "C"))
Original answers     Set(false)
Mutated answers      Set(true)
RunoffSafety         no violation found within the simulation budget
```

To check what was stored, add a temporary test inside the `runoff` module in a disposable checkout.

```quint
run emptyRankingTest = initWithMode("open")
  .then(submitVote("v1", "", []))
  .expect(ballots.length() == 0 and RunoffSafety)
```

```sh
quint test specs/runoff.qnt --main=runoff --backend=typescript --match=emptyRankingTest --max-samples=1
```

1. The original contract passes. In `src/tally.contracts.qnt`, remove `and (ranking.length() > 0)` only from `canAcceptBallot_ensures`. Rerun the test. It fails.
2. Replace the expectation with `.expect(ballots.length() == 1 and ballots[0].ranking == [] and RunoffSafety)`. It passes. The model stored the empty ranking and every safety rule still held.

Regenerate with `lemmascript-quint check src/tally.ts` and remove the temporary test. If the protocol requires every stored ballot to contain a choice, define the following rule and conjoin it with `RunoffSafety`.

```quint
val NonemptyRankingsInv =
  ballots.indices().forall(i => ballots[i].ranking.length() > 0)
```

### What to implement

Add `explain?: boolean` to `MutateContractsOptions`. Start with the TypeScript simulator and Boolean `_valid` helpers. Run the normal mutation check first. Probe each supported survivor in a separate sandbox with the same seed and bounds.

- At each evaluation of the target helper, compare the original and mutated answer sets on the same arguments. A removed guard inside a Boolean equality can change `{false}` to `{true}`.
- On a difference, capture the first argument tuple and both sets. Quint's `q::debug` can print a tagged record and return its mutated set unchanged. Keep diagnostic output separate from violation detection.
- Add optional `explanation` to each JSON result with kind `difference`, `none-observed` or `unavailable`. Include the witness or reason and the run bounds. Use `unavailable` for unsupported helpers, a failed probe or unreadable output. Preserve the original status and exit behavior.

A disabled action can still evaluate a helper. A difference establishes only what the helper returned. Silence can mean a missed input, an unused helper or a redundant clause.

### Acceptance test

Rerun `mutate` at each stage. These are observed results for the five ballot mutations with the stated bounds. Prefer the fixed examples for regression tests since simulation counts can vary.

| Model | Mutations detected | What changed |
|---|---:|---|
| Original | 2 of 5 | No observed difference for empty rankings |
| Wider inputs | 4 of 5 | Existing rules catch a blank voter and an unknown candidate. The empty ranking changes the answer. |
| Wider inputs plus the new rule | 5 of 5 | The new rule catches the stored empty ranking. |

Run `npm run test:mbt` against the unchanged TypeScript session. The revised model matched all 1,560 steps in 60 traces. Both examples concern deliberately altered contracts. Neither demonstrates an application bug.

## Delivery

Ship candidate generation first, once Folio can delete the handwritten builder and retain the collision check. Review explanations separately using Runoff. Leave the decision to strengthen an invariant with the model author.
