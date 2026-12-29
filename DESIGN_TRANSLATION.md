# What does a call mean in a Quint contract?

Design proposal for lemmascript-quint 0.2.0, based on `main` at `2b7509f`.

**Distinguish defined pure functions, abstract pure functions, and contract oracles. When a caller needs a pure function whose definition the translation cannot supply, give the caller a parameter for it.** The protocol decides how much freedom to explore.

## Two independent questions

A LemmaScript function raises two independent questions in Quint:

1. **What does the function mean when referenced in a specification?**
2. **What results does its contract permit?**

The same function can have answers to both simultaneously. Suppose `pick(n)` is a defined pure function returning `0` on input `0` and `1` otherwise, with postcondition `0 <= \result && \result <= 1`, and `mirror(n)` has postcondition `\result === pick(n)`. When `pick`'s definition can be translated faithfully:

```quint
pure def pick(n: int): int = if (n == 0) 0 else 1
pure def pick_valid(n: int): Set[int] = Set(0, 1)
pure def mirror(n: int): int = pick(n)
```

| Expression | Original implementation | Reversed implementation |
|---|---|---|
| `pick(0)` | `0` | `1` |
| `pick_valid(0)` | `{0, 1}` | `{0, 1}` |
| `mirror(0)` | `0` | `1` |
| `mirror_valid(0)` | `{0}` | `{1}` |

All four answers are right at the same time: `pick_valid(0)` explores every result permitted by `pick`'s contract regardless of `pick`'s scalar definition, while `pick(0)`, `mirror(0)`, and `mirror_valid(0)` use `pick`'s mathematical definition.

## When Quint has no definition for `pick`

Now suppose Quint does *not* have a definition for `pick`—either because `pick` is intentionally abstract (e.g., `//@ extern`) or because its body cannot be lowered faithfully into Quint. Consider `mirror` and `delta` (`\result === pick(n) - pick(n)`):

```quint
pure def pick_valid(n: int): Set[int] = Set(0, 1)
pure def mirror(pick: (int) => int, n: int): int = pick(n)
pure def delta(pick: (int) => int, n: int): int = pick(n) - pick(n)
```

What can `mirror(pick, 0)` return? Either bit across conforming interpretations of `pick`. What can `delta(pick, 0)` return? Only zero. Every pure interpretation agrees on that answer even when the contract leaves `pick(0)` open.

Folding the set to one arbitrary element loses a legal answer for `mirror`. Drawing a fresh bit at each occurrence invents −1 and 1 for `delta`. Requiring uniqueness of `pick` rejects both clients. All three approaches miss the same fact. **We can reason about a function before we know which function it is.**

## Translation rule

In LemmaScript, a `//@ pure` function can be part of the mathematical vocabulary of downstream specifications: its definition is meaningful to Dafny independently of its postconditions (for example, replacing Baton's `countDone` body with `return 0` preserves its individual postcondition `0 <= \result <= jobs.length` while breaking the Dafny proof of `jobConservation`). Being underspecified by postconditions is therefore different from being abstract.

Accordingly, the translation distinguishes three categories:

1. **Defined pure functions.** Export a scalar definition `f` directly for local functions whenever the translation can express their exact meaning faithfully—either from an exact definitional contract (`\result === E`) or from a recognized structural body of a pure function (the structural list folds already supported on `main`).
2. **Abstract or unlowered pure functions.** Never synthesize an arbitrary fallback like `.fold(-1, ...)`. Instead, every emitted definition that calls the function as a value receives a typed parameter (`model_f`). Pass the parameter through callers transitively, and reuse the same parameter at every occurrence—including in quantifiers and in predicates on candidate results. Although they share the same parameterization mechanism, the two cases differ conceptually:
   - **Abstract:** the specification intentionally leaves the function open (e.g., `//@ extern` and imported pure declarations, which are conservatively kept parameterized even when their contract is an exact equation `\result === E`).
   - **Unlowered:** the function has a definite meaning in LemmaScript/Dafny that the translator cannot express (e.g., a search loop or general recursion). Supplying a concrete Quint interpretation for an unlowered function incurs a correspondence obligation if we want to preserve the original specification exactly.
3. **Contract oracles.** Keep `f_requires`, `f_ensures` and, when a complete finite candidate domain is available, `f_valid`. For fixed interpretations of all referenced functions, `f_valid` enumerates every result permitted by `f`'s contract. The existence of a scalar definition for `f` does not restrict this enumeration to its actual return value:

```text
f_valid(x) = { r in D(x) | f_ensures(x, r) }
```

| Category | Generated definition | Meaning |
|---|---|---|
| Defined pure function | `f(...)` | Faithful translation of an exact contract or recognized pure body |
| Abstract / unlowered pure function | `mirror(pick, n)` | Client parameterized by an interpretation |
| Contract oracle | `f_ensures`, `f_valid` | Contract relation and all contract-permitted results |

Supplying `p` gives `mirror_valid(p, n) = Set(p(n))`. It leaves `pick_valid(n)` unchanged. A contract with no scalar consumers needs no extra machinery.

This keeps assertions meaningful. With `p(0) = 0`, the assertion `mirror_ensures(p, 0, 1)` must fail. Asking whether *some* admissible function could return 1 would let it pass.

## What a successful check establishes

| Question | How the protocol supplies the function or result | Scope of the answer |
|---|---|---|
| Does this particular policy work? | Supply a named pure Quint definition. Check its result belongs to the contract at every relevant input. | That policy. Relating it to TypeScript needs separate evidence. |
| Does every admissible pure function work? | On a closed finite input domain, choose an admissible table at initialization. Keep it fixed across calls and steps. Explore all such tables. | All covered interpretations in the checked model. Two inputs and two outputs give four tables. In general there can be exponentially many. |
| Is a step safe for any allowed result? | Choose from `f_valid(args)` once in the action. Reuse that result when checking the same call. | A transition that can choose afresh next time. This can admit extra traces. A safety proof transfers if the model covers the concrete transitions. A counterexample may require replay. |

A protocol can mix these choices. State which choices a claimed invariant covers. A singleton check such as `f_valid(x) == Set(policy(x))` on the entire relevant domain can justify replacing a relation with that policy. Simple membership cannot.

## Two examples from the pilot

**Runoff.** The action already picks an index from `findVoter_valid(ballots, voter)` and uses it to update the ballots. Pass that same index to the postcondition.

```quint
upsertBallot_ensures((bs, who) => idx, ballots, voter, ranking, nextBallots)
```

This constant function is valid here because every lookup in this check uses exactly the chosen argument pair. A later lookup for another voter would require a real function.

**Quintet.** Direct requests explore the placement relation. Waitlist promotion examines several party sizes and uses an explicit leftmost search. Weakening the placement contract can still expose wasted capacity on a direct request. This experiment makes no claim about all promotion policies. A useful future simplification is to specify eligibility in terms of whether a party fits, leaving the placement index out of that decision.

## What the translation still owes us

A well-typed parameter can return 2. Check admissibility for every relevant argument, including nested calls. Check that each required result set is nonempty. An empty choice can disable an action and hide a failure. Check these obligations independently of the transitions they justify.

Admissibility can also be a property of an entire family of functions, because contracts can constrain multiple interpretations jointly. When a protocol explores abstract or weakened interpretations of related functions (such as a family of status counters constrained jointly by a conservation contract), admissibility must be checked against both the individual contracts and any joint constraints.

Candidate enumeration needs its own definedness argument. For example, a proof that the actual result indexes a list safely does not justify evaluating `readAt(xs, r)` on every candidate `r`. Preserve guards or decline enumeration when that argument is missing. Keep this separate from deciding what a pure call means.

## Decision

Retire the arbitrary `.fold(-1, ...)` fallback for 0.2.0. Keep faithful translations of defined pure functions (exact definitional contracts and recognized structural folds of pure functions), keep contract oracles (`f_ensures`, `f_valid`), and parameterize callers of abstract or unlowered pure functions by an explicit interpretation. Keep uniqueness as one possible justification for supplying a scalar, and resist adding more machinery until the case studies demand it. Start with the six searches actually called in Quintet, Runoff, and Raft; review the hand-written interpretations and the scope of each check, and address partial-call enumeration, capture-free result naming, and supplied-function validation in the 0.2.0 implementation branch.
