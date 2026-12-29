# What does a call mean in a Quint contract?

Design proposal for lemmascript-quint 0.2.0, based on `main` at `2b7509f`.

**Export the contract as a relation. When a caller needs a particular pure function that the contract does not define, give the caller a parameter for it.** The protocol decides how much freedom to explore.

## The smallest example

Suppose `pick(n)` promises 0 or 1. Its verified TypeScript implementation returns 0 on input 0 and 1 otherwise. Two other functions have exact postconditions.

```quint
pure def pick_valid(n: int): Set[int] = Set(0, 1)
pure def mirror(pick: (int) => int, n: int): int = pick(n)
pure def delta(pick: (int) => int, n: int): int = pick(n) - pick(n)
```

What can `mirror(0)` return? Either bit across conforming implementations. What can `delta(0)` return? Only zero. Every pure implementation agrees on that answer even though the contract leaves `pick(0)` open.

Folding the set to one arbitrary element loses a legal answer for `mirror`. Drawing a fresh bit at each occurrence invents −1 and 1 for `delta`. Requiring uniqueness of `pick` rejects both clients. All three approaches miss the same fact. **We can reason about a function before we know which function it is.**

## Translation rule

**Implementation invariance.** Two implementations with identical signatures and contracts produce the same contract-facing Quint definitions, regardless of their bodies. Changing an implementation without changing its contract must leave contract adequacy checking unchanged.

Keep `f_requires`, `f_ensures` and, when a complete finite candidate domain is available, `f_valid`. For fixed meanings of all the callees, on inputs satisfying the precondition,

```text
f_valid(x) = { r in D(x) | f_ensures(x, r) }
```

- An exact definitional contract such as `\result === E` supplies a scalar definition `f` directly, because the definition follows from the contract itself.
- A faithful translation of a recognized body never changes contract-facing definitions or removes a caller's parameter. Export it separately as `f_impl` when available, so a protocol can explicitly supply it when checking that particular implementation.
- Otherwise, keep the relation. Each emitted definition that calls the missing function as a value receives a typed parameter. Pass it through callers transitively. Reuse the same parameter at every occurrence, including in quantifiers and in predicates on candidate results.
- Supplying `p` gives `mirror_valid(p, n) = Set(p(n))`. It leaves `pick_valid(n)` unchanged. A contract with no scalar consumers needs no extra machinery.

| Generated definition | Meaning |
|---|---|
| `pick_ensures` | Contract relation |
| `pick_valid` | All permitted results |
| `pick_impl` | Particular translated implementation, when available |
| `mirror(pick, n)` | Client parameterized by an interpretation |

This keeps assertions meaningful. With `p(0) = 0`, the assertion `mirror_ensures(p, 0, 1)` must fail. Asking whether *some* admissible function could return 1 would let it pass.

## What a successful check establishes

| Question | How the protocol supplies the function or result | Scope of the answer |
|---|---|---|
| Does this particular policy work? | Supply a named pure Quint definition (handwritten or an exported `f_impl`). Check its result belongs to the contract at every relevant input. | That policy. Relating a handwritten policy to TypeScript needs separate evidence; `f_impl` comes from a recognized body translation. |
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

Admissibility can also be a property of an entire family of functions, because contracts can constrain multiple interpretations jointly. For example, in Baton each status counter only promises `0 <= \result <= jobs.length`, while a conservation contract relates all five counters together; even then, swapping two counters still satisfies both the individual bounds and conservation unless the contracts tie each counter to its status. Separating `f_impl` from contract-facing definitions exposes this kind of joint underspecification instead of hiding it behind body translations.

Candidate enumeration needs its own definedness argument. For example, a proof that the actual result indexes a list safely does not justify evaluating `readAt(xs, r)` on every candidate `r`. Preserve guards or decline enumeration when that argument is missing. Keep this separate from deciding what a pure call means.

## Decision

Retire the arbitrary fallback for 0.2.0. Keep contract-facing output invariant under implementation changes, exporting recognized bodies separately as `f_impl` rather than substituting them for contracts. Keep uniqueness as one possible justification for supplying a scalar, and resist adding more machinery until the case studies demand it. Review the hand-written and `f_impl` interpretations and the scope of each check before automating more. For the separate 0.2.0 implementation branch, establish the `--bodies` versus `--no-bodies` invariance regression property first, validate the design end-to-end on Baton before migrating the remaining case studies, and address partial-call enumeration and supplied-function validation alongside it.
