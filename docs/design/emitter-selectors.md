# Preserve contract results across generated calls

**Original finding** · Emitter only · Reproduced on `bd4c3bb` with LemmaScript 0.6.24 and Quint 0.35.1

A generated caller can exclude a result that the verified implementation returns. This happens when the emitter treats a set of permitted integer results as a single deterministic answer. The failure occurs before any handwritten protocol or test driver is involved.

## Decision

Keep the full `fn_valid` set available for nondeterministic use. Allow a scalar call inside another generated definition only when the translation preserves the callee’s value. An exact definition or supported faithful body translation can supply that value. For a selector derived from a relation, prove uniqueness and check the candidate set is a singleton at evaluation. Existence still depends on the verified implementation and valid inputs.

1. Track the origin of each helper in [the emitter](../../src/emit.ts). Distinguish a translated body, an exact definition and a selector synthesized from an oracle.
2. Check dependencies transitively across preconditions, postconditions and helpers. If a scalar dependency lacks evidence, fail strict emission with the caller, clause, callee and reason. Suggest a defining postcondition or explicit use of the set in Quint.
3. Recompute the check after each contract mutation. Report unsupported emission separately from invariant violations.

## Reproduction

Save this as `choice.ts`.

```ts
//@ backend dafny
export function pick(n: number): number {
  //@ verify
  //@ pure
  //@ ensures 0 <= \result && \result <= 1
  return n === 0 ? 0 : 1;
}
export function mirror(n: number): number {
  //@ verify
  //@ pure
  //@ ensures \result === pick(n)
  return pick(n);
}
```

Dafny verified both functions. TypeScript returns `mirror(0) === 0`. The generated `pick_valid(0)` correctly contains both 0 and 1. On that revision, the emitter also defined a scalar helper.

```quint
pure def pick(n: int): int =
  pick_valid(n).fold(-1, (_acc, _r) => _r)
```

The caller uses that single value in `mirror_ensures` and `mirror_valid`. On the tested backend it selected 1 for both inputs. The generated relation therefore excludes the real result of `mirror(0)`. The fold also returns its initial value when the set is empty. The old emitter only checked that the referenced helper existed.

Save this as `probe.qnt` beside the source.

```quint
module probe {
  import choice_contracts.* from "./choice.contracts"
  run oracleTest = pick_valid(0) == Set(0,1)
  run mirrorZeroTest = 0.in(mirror_valid(0))
  run mirrorOneTest = 1.in(mirror_valid(1))
}
```

```sh
lsc check --backend=dafny choice.ts
lemmascript-quint check choice.ts
quint test probe.qnt --backend=typescript --seed=0x42
```

On the original revision the first two commands succeed and `mirrorZeroTest` fails. With [strict scalar checking](../../TRANSLATION.md#scalar-selectors-and-relational-calls), the second command rejects the use of `pick` in `mirror`. To inspect the set alone, run `lemmascript-quint check choice.ts --include=pick` and keep only `oracleTest` in the probe.

For the deterministic control, replace the bound with `//@ ensures \result === (n === 0 ? 0 : 1)`, change `oracleTest` to expect `Set(0)`, and run all three commands on the full module. All three tests pass.

## Acceptance checks

- The example either preserves both concrete calls or produces an actionable diagnostic. A result that depends on set iteration order fails the regression.
- The exact-definition control emits successfully. Repeated calls to a pure function with identical arguments agree.
- An empty oracle cannot silently produce `-1`. A singleton containing `-1` remains valid.
- Exercise a nested caller and a mutation that removes the only uniqueness constraint.
- Check existing consumers of synthesized helpers, especially `findContiguous` in waitlist contracts. Document any newly rejected uses and their migration.

**Scope** · Handwritten action guards, input generation and invariant coverage stay on their own branches.
