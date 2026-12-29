# How LemmaScript Translates to Quint

This document explains, in plain English, what `lemmascript-quint`’s emitter (`src/emit.ts`) actually translates from a verified TypeScript file into a `.contracts.qnt` module—and why it draws the boundary where it does.

---

## 1. The Core Principle: Export Contracts, Not Arbitrary Code

LemmaScript and Quint solve complementary halves of verification:

- **LemmaScript (Dafny / Lean)** proves **code ⇒ contract** for a single function call across *all* unbounded inputs (e.g., arrays of any length $N$).
- **Quint** checks **contract ⇒ system invariants** across concurrent actors, clocks, retries, crashes, and message reordering on a finite instance.

Quint—like TLA+—deliberately **forbids general recursion and mutable loops**, because a model checker must evaluate every transition to termination. Meanwhile, LemmaScript’s `//@ requires` and `//@ ensures` annotations are *already* declarative first-order logic over finite collections.

Therefore, the emitter does **not** try to compile arbitrary TypeScript function bodies into Quint. Instead, it reads the resolved Typed IR from `lsc info --typed --bodies` and emits:

1. **Shared data types** (records, discriminated unions, and helper accessors).
2. **Contract predicates** (`<fn>_requires` and `<fn>_ensures`) directly from `//@ requires` and `//@ ensures`.
3. **Nondeterministic contract oracles** (`<fn>_valid`) whenever a function’s postcondition pins its return value into a finite scalar set—so Quint explores *every* return value the LemmaScript contract permits, catching contracts that are too weak even when the implementation is correct.
4. **Pure non-recursive helpers** (`<fn>`) *only* when the function is either defined directly by its contract (`//@ ensures \result === E`) or matches one of five strictly-checked structural list-fold patterns.

If an implementation uses complex recursion or loops (such as a search loop or CRDT collection merge), its body is simply not emitted—only its contract predicates and (when bounded) its oracle are exported.

---

## 2. How Types Translate

| TypeScript / LemmaScript | Generated Quint | Notes |
|---|---|---|
| `boolean` | `bool` | Exact match. |
| `number` (integer / `nat`) and `bigint` | `int` | Quint `int` is arbitrary-precision mathematical integer, matching LemmaScript’s `int` and `bigint`. |
| `string` and string literal unions (`"a" \| "b"`) | `str` | String unions erase to `str` in Quint. |
| `T[]` | `List[T]` | Ordered sequence. |
| `Set<T>` | `Set[T]` | Finite set. |
| `Map<K, V>` / `Record<K, V>` | `K -> V` | Quint map type. |
| `[A, B]` (heterogeneous tuple) | `(A, B)` | Fixed-arity tuple. |
| `interface R { a: T; b: U }` | `type R = { a: T, b: U }` | Record type. |
| Discriminated union (`tag` / `kind`) | Sum type (`\| Free \| Held({ holdId: int })`) | Plus generated tag tests and total field projections (see below). |
| Type alias `type X = T` | `type X = T` | Preserves alias. |
| Opaque type | `type X = int` | Abstract identifier domain. |
| `real`, floating-point literals, `number / number` | **Error (rejected)** | Quint has no real/floating-point arithmetic; silently lowering to `int` would be unsound. |
| `T \| undefined`, `T \| null`, functions, `unknown` | **Error (rejected)** | Not silently defaulted to `int`; fails closed with a diagnostic. |

### Discriminated Unions: Tag Tests and Total Projections

In TypeScript, a contract can write `s.tag === "held" && s.holdId === id`. Quint sum types don’t allow bare `.tag` or `.holdId` dot-access across variants, so for a union like:

```ts
export type Seat =
  | { tag: "free" }
  | { tag: "held"; holdId: number }
  | { tag: "confirmed"; holdId: number }
```

the emitter generates:

1. **The sum type** with PascalCase constructors:
   ```quint
   type Seat =
     | Free
     | Held({ holdId: int })
     | Confirmed({ holdId: int })
   ```
2. **One tag-test predicate per variant** (`Seat_is_free`, `Seat_is_held`, `Seat_is_confirmed`), rewriting `s.tag === "held"` to `Seat_is_held(s)` and `s.tag !== "held"` to `not(Seat_is_held(s))`.
3. **One total field projection per payload field** (`Seat_holdId`), matching every variant that carries that field and returning a typed default (`0`, `""`, `false`, `[]`, `Set()`, etc.) for variants that don’t. In any guarded expression like `Seat_is_held(s) and Seat_holdId(s) == holdId`, the default arm is never observed.
4. **Union constructors** when a record literal carries the discriminant (e.g., `{ tag: "held", holdId }` becomes `Held({ holdId: holdId })`, and `{ tag: "free" }` becomes `Free`).

---

## 3. How Contract Expressions and Quantifiers Translate

### Operators and Records

- Equality/logic: `===` → `==`, `!==` → `!=`, `&&` → `and`, `||` → `or`, `!x` → `not(x)`, `==>` → `implies`, `<==>` → `iff`.
- Membership (`x in C`) and collection methods:
  - On `Set[T]`: `x in s` and `s.has(x)` → `x.in(s)`
  - On `K -> V` (Map): `k in m` and `m.has(k)` → `k.in(m.keys())`; `m.get(k)` / `m.get(k)!` → `m.get(k)`; `m.keys()` → `m.keys()`
  - On `List[T]`: `x in xs` and `xs.includes(x)` → `xs.indices().exists(_idx => (xs[_idx] == x))`
- Collection sizes: `arr.length` → `arr.length()`, `set.size` → `set.size()`, `map.size` → `map.keys().size()`.
- Conditionals: `c ? a : b` → `(if (c) a else b)`.
- Record updates/spreads: `{ ...c, text, clock: n }` → `{ ...c, text: text, clock: n }`; an empty override `{ ...c }` emits `c`.
- Quint reserved words used as parameter names (such as `item`, `all`, `val`, `result`) are safely prefixed (`_item`, `_all`, …).

### Bounded Quantifiers (`forall` and `exists`)

Quint requires every quantifier to iterate over an explicit finite `Set`. The emitter inspects the guard of `forall(v, guard ==> body)` or the conjuncts of `exists(v, guard)` to extract a finite domain for `v`:

- **Array index domain:** `0 <= v && v < xs.length` → `xs.indices()` (idiomatic Quint and supported natively by Apalache as well as TLC).
- **Interval bounds:** `lo <= v && v < hi` → `lo.to(hi - 1)`; `lo <= v && v <= hi` → `lo.to(hi)`; shifted upper bounds like `v + k <= n` → `lo.to(n - k)`.
- **Collection membership domains:** `v in s` / `s.has(v)` → `s`; `v in m` / `m.has(v)` → `m.keys()`; `v in xs` / `xs.includes(v)` → `xs.foldl(Set(), (_s, _el) => _s.union(Set(_el)))`.
- **Point equality:** `v === val` → `Set(val)`.
- **Disjunctions of bounded ranges (frame conditions):**
  `(0 <= i && i < start) || (start + k <= i && i < seats.length)` → `0.to(start - 1).union((start + k).to(seats.length() - 1))`.
- **Preserving extra conjuncts (soundness rule):** If a guard contains additional conditions—such as a *second* lower/upper bound (`0 <= i && lo2 <= i && i < n`), a bound alongside `i === 0`, or an extra filter (`xs[i] > 0`)—nothing is ever dropped. The extracted finite set serves as a sound superset domain, and all remaining conjuncts are preserved inside `implies` (for `forall`) or `and` (for `exists`).
- **Unbounded quantifiers** (e.g., `forall(x, x >= 0 ==> x + 1 > x)` with no finite upper bound) **fail closed** with an error diagnostic.

---

## 4. What Gets Emitted for Each Function

For every function `fn(p1, ..., pn): R` in the module (or in the `--include` allowlist plus its transitive local dependencies), the emitter produces up to four definitions:

### 1. Precondition Predicate: `fn_requires(p1, ..., pn): bool`
Emitted whenever `fn` has one or more `//@ requires` clauses, conjoined with `and`. Protocol actions can assert `fn_requires(...)` at call sites to verify that the system actually satisfies the function’s assumptions.

### 2. Pure Non-Recursive Helper: `fn(p1, ..., pn): R`
Quint protocol specs often call pure helpers (like `isFreeBlock`, `stampGe`, `countFree`, or `holdBlock`). Because Quint forbids general recursion, the emitter lowers `fn` to a `pure def` in **only two sound ways**:

- **Path A — Definitional Contract (`//@ ensures \result === E`):**
  If any postcondition directly equates `\result` to a non-recursive expression `E` (that does not mention `\result` or `fn`), `fn` is emitted straight from `E`.
  - *Example (Folio):* `changeText` has `//@ ensures \result === (c.deleted ? c : { ...c, text, textClock: clock, textActor: actor })` → emitted directly as `pure def changeText(...)`.
- **Path B — Verified Structural List Folds (requires `--bodies`):**
  If there is no definitional contract, the emitter checks whether `fn`’s TypeScript body matches one of five exact, strictly verified structural recursion schemas—and rejects (fails closed) if *any* argument, base case, or variable reference deviates:
  1. **List-sum fold** (`countFree`, `countHeldBy`, `countVotesFor`, `sumActiveVotes`): base `xs.length === 0 => base`, recursive step `term(xs[0]) + fn(xs.slice(1), unchanged...)` → `xs.foldl(base, (_acc, _el) => _acc + term)`.
  2. **First-match scan** (`firstActiveChoice`): base `xs.length === 0 => base`, `if (cond(h)) return val(h); return fn(xs.slice(1), unchanged...)` → `xs.foldl({ _found: false, _val: base }, (_acc, h) => if (_acc._found) _acc else if (cond) { _found: true, _val: val } else _acc)._val` (unconditionally sound even if `val` can equal `base`).
  3. **Repeat-list constructor** (`makeFreeSeats`, `repeatVal`): base `n === 0 => []`, recursive step `[elem, ...fn(n - 1, unchanged...)]` (where `elem` doesn’t depend on `n`) → `range(0, n).foldl([], (_acc, _i) => _acc.append(elem))`.
  4. **Structural list map** (`confirmSeats`, `releaseSeats`, `reclaimExpired`): base `xs.length === 0 => []`, `const h = xs[0]; const rest = fn(xs.slice(1), unchanged...)`, pure element branches returning `[expr(h), ...rest]` → `xs.foldl([], (_acc, h) => _acc.append(...))`.
  5. **Index-range slice update** (`holdBlock`): base `xs.length === 0 => []`, `start === 0` replaces `k` elements with constant `newElem` via `fn(xs.slice(1), 0, k - 1, unchanged...)`, else preserves `xs[0]` via `fn(xs.slice(1), start - 1, k, unchanged...)` → `range(0, xs.length()).foldl([], ...)`.

If a function matches neither Path A nor Path B (e.g., `mergeCell` or recursive `lookup`/`merge` in Folio, or `findContiguous` in Quintet), no body-based `pure def` is emitted.

### 3. Postcondition Relation: `fn_ensures(p1, ..., pn, res): bool`
Emitted whenever `fn` has one or more `//@ ensures` clauses, binding `\result` to `res` (or `_res`, `__res`, … to avoid collisions with parameters, quantifier binders, or referenced identifiers) and conjoining all clauses with `and`.

### 4. Bounded Nondeterministic Oracle: `fn_valid(p1, ..., pn): Set[R]` (and Selector `fn`)
When `R` is `bool` (domain `Set(true, false)`) or `int`/`nat` and `fn`’s `//@ ensures` clauses bound `\result` into a finite integer set `D` (either in a single clause like `\result === -1 || (0 <= \result && \result + k <= seats.length)` or across separate `//@ ensures` lines like `0 <= \result` and `\result <= n`):

```quint
pure def findContiguous_valid(seats: List[Seat], k: int): Set[int] =
  Set((-1)).union(0.to(seats.length() - k)).filter(_r => findContiguous_ensures(seats, k, _r))
```

This `Set[R]` contains **every return value permitted by your LemmaScript contract**.
- In a Quint action, `nondet start = findContiguous_valid(seats, k).oneOf()` lets the model checker choose *any* contract-admitted return value. If you delete a critical `//@ ensures` clause (such as completeness), `findContiguous_valid` widens to include bad answers (like `-1` when seats are free), and Quint immediately violates the system invariant.

### Scalar selectors and relational calls

For bounded integer functions without an exact definition or a supported structural body, the emitter asks Dafny to verify one lemma per candidate. Given the same inputs and preconditions, two results satisfying all postconditions must be equal. The emitter constructs the lemma from the current typed IR in a temporary directory. It abstracts field reads, indexing and pure calls as arbitrary functions shared by the two evaluations. This can leave valid selectors unproved.

**Uniqueness and existence are separate.** Verify the source implementation with LemmaScript and establish its preconditions at the call site. The uniqueness lemma proves at most one result. The generated selector uses `getOnlyElement()` and checks the precondition when present. An empty set, an invalid call or multiple results cause an evaluation error in the Quint simulator. For symbolic verification, check preconditions and oracle nonemptiness explicitly in the protocol.

If Dafny is missing, times out, rejects an obligation or cannot handle the input, the bounded oracle remains available. No scalar selector is synthesized. The manifest distinguishes `definitions`, `folds`, proved `selectors` and set-only `relational` functions. See `unproven` for the underlying reasons.

For example, suppose `pick(n)` may return either 0 or 1. With the single postcondition `\result === pick(n)`, the caller becomes a relation.

```quint
pure def mirror_valid(n: int): Set[int] = pick_valid(n)
pure def mirror_ensures(n: int, res: int): bool = res.in(mirror_valid(n))
```

Within one defining expression the emitter shares choices for equal arguments, including across nested relational wrappers. Thus `pick(x) - pick(x)` can only be zero. Supported expressions include calls, literals, integer addition, subtraction, multiplication and comparisons. Branches, quantifiers, extra clauses and unsupported scalar contexts fail strict emission when they require an unresolved choice. Calls to local functions with preconditions are guarded by `<callee>_requires` in relational composition, contract predicates, and oracle domains so out-of-precondition candidates are excluded instead of crashing evaluation. Different top-level evaluations do not share a choice history. Large products of independent choices can be expensive.

**Mutation testing.** Each changed contract gets new obligations. The runner tries the full relation first. If losing a previously proved selector prevents compilation, simulation can search for a counterexample using the minimum and maximum permitted answers in the temporary sandbox. The report identifies the witness used. A witness requires a counterexample trace to count as killed. Without one, the original emission or typecheck error stands. Public emission and symbolic verification do not use these witnesses.

---

## 5. Structured Outputs and the Candidate-Domain Boundary

For **scalar** returns (`bool` or bounded `int`), `fn_valid` is synthesized automatically from the `//@ ensures` bounds.

For **structured record or list** returns (such as Folio’s `mergeCell(a: Cell, b: Cell): Cell`), the emitter cannot blindly enumerate all infinite `Cell` values. Instead:
- The emitter exports the exact relation `mergeCell_ensures(a, b, res): bool`.
- The handwritten Quint protocol model supplies a small finite **candidate domain** `U(a, b)` and filters it through `mergeCell_ensures`:
  ```quint
  pure def candidates(a: Cell, b: Cell): Set[Cell] =
    universe(a, b).filter(res => mergeCell_ensures(a, b, res))
  ```
- **Important caveat:** Any invariant hardcoded into `universe(a, b)` (for instance, fixing `id: a.id` before filtering) will mask mutations to the corresponding `//@ ensures` clause. Keep `universe` broad enough to offer the bad values you expect the contract to forbid, and verify `candidates(a, b).size() > 0` so an inconsistent contract never silently disables transitions.

---

## 6. Strictness and Failure Semantics

Emission is **strict by default**:
- Any `//@ requires` or `//@ ensures` clause containing an unsupported construct (unbounded quantifier, `real` arithmetic, unsupported type, unsupported operator) produces a structured `QuintDiagnostic` and fails with `QuintEmitError` instead of silently emitting a comment.
- Any emitted contract that calls another function in the same TypeScript file which has no non-recursive Quint lowering fails immediately with a diagnostic naming the missing helper.
- On CLI emission or `quint typecheck` failure, any pre-existing stale `.contracts.qnt` file is removed so downstream `quint run` commands can never silently validate against stale contracts.
- Pass `--allow-omitted` only when you explicitly want a best-effort preview while debugging.

---

## 7. End-to-End Examples

### Scalar Search Oracle (Quintet’s `findContiguous`)

```ts
export function findContiguous(seats: Seat[], k: number): number {
  //@ ensures k <= 0 ==> \result === -1
  //@ ensures \result === -1 || (0 <= \result && \result + k <= seats.length)
  //@ ensures \result >= 0 ==> isFreeBlock(seats, \result, k)
  //@ ensures \result >= 0 ==> forall(s, 0 <= s && s < \result ==> !isFreeBlock(seats, s, k))
  //@ ensures k > 0 && \result === -1 ==> forall(s, 0 <= s && s + k <= seats.length ==> !isFreeBlock(seats, s, k))
  ...
}
```

Translates to:

```quint
pure def findContiguous_ensures(seats: List[Seat], k: int, res: int): bool =
  (((k <= 0) implies (res == (-1)))) and
  (((res == (-1)) or ((0 <= res) and ((res + k) <= seats.length())))) and
  (((res >= 0) implies isFreeBlock(seats, res, k))) and
  (((res >= 0) implies 0.to((res - 1)).forall(s => not(isFreeBlock(seats, s, k))))) and
  ((((k > 0) and (res == (-1))) implies 0.to((seats.length() - k)).forall(s => not(isFreeBlock(seats, s, k)))))

pure def findContiguous_valid(seats: List[Seat], k: int): Set[int] =
  Set((-1)).union(0.to((seats.length() - k))).filter(_r => findContiguous_ensures(seats, k, _r))
```

### Structured Record Relation + Definitional Spread (Folio’s `mergeCell` & `changeText`)

```ts
export function mergeCell(a: Cell, b: Cell): Cell {
  //@ requires a.id === b.id
  //@ ensures \result.id === a.id
  //@ ensures \result.deleted === (a.deleted || b.deleted)
  ...
}

export function changeText(c: Cell, text: string, clock: number, actor: bigint): Cell {
  //@ ensures \result === (c.deleted ? c : { ...c, text, textClock: clock, textActor: actor })
  return c.deleted ? c : { ...c, text, textClock: clock, textActor: actor };
}
```

Translates to:

```quint
pure def mergeCell_requires(a: Cell, b: Cell): bool =
  ((a.id == b.id))

pure def mergeCell_ensures(a: Cell, b: Cell, res: Cell): bool =
  ((res.id == a.id)) and
  ((res.deleted == (a.deleted or b.deleted))) and
  ...

pure def changeText(c: Cell, text: str, clock: int, actor: int): Cell =
  (if (c.deleted) c else { ...c, text: text, textClock: clock, textActor: actor })

pure def changeText_ensures(c: Cell, text: str, clock: int, actor: int, res: Cell): bool =
  ((res == (if (c.deleted) c else { ...c, text: text, textClock: clock, textActor: actor })))
```

---

## 8. Simulation vs. Exhaustive Verification (`quint verify`)

Generated `.contracts.qnt` modules work with Quint's simulator (`quint run`), its unit-test runner (`quint test`), and its exhaustive model-checking front-end (`lemmascript-quint verify` / `quint verify`):

- **TLC (`--verifier=tlc`):** Explicit-state exhaustive model checking over finite-state protocol modules (e.g., Runoff's `runoff_exhaustive` proves all 20,561 transitions / 1,539 distinct states in ~1.2 s). Supports dynamic ranges such as `0.to(res - 1)` from leftmost-uniqueness contracts.
- **Apalache (`--verifier=apalache`):** Symbolic SMT bounded model checking. Emitting `xs.indices()` for `0 <= i && i < xs.length` avoids Apalache's constant-range restriction on array scans, though contracts containing symbolic upper bounds like `0.to(res - 1)` currently require TLC rather than Apalache.

