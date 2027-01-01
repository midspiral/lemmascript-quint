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
4. **Defined pure helpers** (`<fn>`) *only* when the function is either defined directly by its contract (`//@ ensures \result === E`) or matches one of five strictly-checked structural list-fold patterns.
5. **Parameterized calls to abstract or unlowered pure functions** (`model_<fn>`): when an emitted definition calls a pure `//@ extern` function or an unlowered local function that has an emitted contract (`<fn>_ensures`), the emitter never invents an arbitrary fallback choice (such as `.fold(-1, ...)`). Instead, every caller receives an explicit typed interpretation parameter (`model_<fn>`) threaded transitively through its own callers.
6. **Opt-in flat-record candidate generators** (`<fn>_universe` and `<fn>_candidates`) when selected via `--candidates=<fn1,fn2>`.

If an implementation uses complex recursion or loops (such as a search loop or CRDT collection merge), its body is not lowered—its contract predicates and (when bounded) its oracle are exported, and any emitted definition calling it as a value is parameterized by an interpretation. See [DESIGN_TRANSLATION.md](DESIGN_TRANSLATION.md) for the full 0.2.0 semantics rationale.

---

## 2. How Types Translate

| TypeScript / LemmaScript | Generated Quint | Notes |
|---|---|---|
| `boolean` | `bool` | Exact match. |
| `number` (integer / `nat`) and `bigint` | `int` | Quint `int` is arbitrary-precision mathematical integer, matching LemmaScript’s `int` and `bigint`. Because Quint has no separate `nat` type, nonnegativity (`>= 0`) is enforced by filtering discovered finite domains (`nat` quantifier binders, `nat`-returning `_valid` oracles, and `nat` fields in `--candidates`), not injected into standalone `_requires`/`_ensures` predicates (see Sections 3–5). |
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
- Signed integer division and remainder (`bigint /`, `number %`, `bigint %`): lowered on demand to collision-free truncating helpers (`__lsq_truncDiv`, `__lsq_truncMod`) matching LemmaScript's `JSTruncDiv` / `JSRem` across Quint's TypeScript, Rust, TLC, and Apalache backends. Real division (`number / number`) remains rejected.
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
- **Boolean binders (`v: boolean`):** enumerated directly over `Set(true, false)` with the full body preserved in place.
- **Disjunctions of bounded ranges (frame conditions):**
  `(0 <= i && i < start) || (start + k <= i && i < seats.length)` → `0.to(start - 1).union((start + k).to(seats.length() - 1))`. Non-Boolean quantifier disjunctions require every branch's domain and branch prefix to be syntactically total.
- **Preserving extra conjuncts and definedness (Obligation 2):** If a guard contains additional conditions—such as a *second* lower/upper bound (`0 <= i && lo2 <= i && i < n`), a bound alongside `i === 0`, or an extra filter (`xs[i] > 0`)—nothing is ever dropped. The extracted finite set serves as a sound superset domain, and all remaining conjuncts are preserved in order inside `implies` (for `forall`) or `and` (for `exists`). Domain extraction scans conjuncts left-to-right, stops at the first safe cover, never hoists a partial domain past an unsafe predecessor, and rejects any quantifier where an unchosen non-total conjunct precedes a chosen domain bound (e.g., `xs[i] > 0 && 0 <= i && i < xs.length`) or where prefix factoring would cross a non-total conjunct. See [DESIGN_DEFINEDNESS.md](DESIGN_DEFINEDNESS.md).
- **Natural-number binders (`v: nat`):** An upper bound gives a finite fallback range starting at zero (`i < xs.length` → `xs.indices()`, `i <= n` → `0.to(n)`). As with any completed numeric interval, the scan can still refine it with a later overflow-free lower bound (`r <= n && n <= r` → `n.to(n)`) or a strictly tighter total domain — a point equality (`i + k <= n && i === 0` → `Set(0)`), collection membership (`i <= N && s.has(i)` → `s`), `arr.indices()`, or a tight disjunction (guarding computed arithmetic refinements with the range's non-emptiness test when bounds are symbolic). Discovered domains that may contain negative integers are intersected with `>= 0` using a hygienic binder.
- **Unbounded or unsafe partial quantifiers** (e.g., `forall(x, x >= 0 ==> x + 1 > x)`, `forall(i, xs[i] > 0 && 0 <= i && i < xs.length ==> ...)`, or `forall(i, i !== skip && xs.length > 0 && i === firstOf(xs) ==> ...)`) **fail closed** with an error diagnostic.

---

## 4. What Gets Emitted for Each Function

For every function `fn(p1, ..., pn): R` in the module (or in the `--include` allowlist plus its transitive local dependencies), the emitter produces up to four definitions (plus opt-in `fn_universe` and `fn_candidates` when listed in `--candidates`):

### 1. Precondition Predicate: `fn_requires(model_..., p1, ..., pn): bool`
Emitted whenever `fn` has one or more `//@ requires` clauses, conjoined with `and` (with leading `model_<callee>` parameters if any clause calls an abstract or unlowered pure function). Protocol actions can assert `fn_requires(...)` at call sites to verify that the system actually satisfies the function’s assumptions.

### 2. Pure Non-Recursive Helper: `fn(model_..., p1, ..., pn): R`
Quint protocol specs often call pure helpers (like `isFreeBlock`, `stampGe`, `countFree`, or `holdBlock`). Because Quint forbids general recursion, the emitter lowers `fn` to a `pure def` in **only two sound ways** (and never lowers impure `//@ havoc` functions):

- **Path A — Definitional Contract (`//@ ensures \result === E`):**
  For local functions, if any postcondition directly equates `\result` to a non-recursive expression `E` (that does not mention `\result` or `fn`), `fn` is emitted straight from `E`. Pure `//@ extern` and imported declarations are conservatively kept parameterized as `model_<fn>` even when their contract has the form `\result === E`.
  - *Example (Folio):* `changeText` has `//@ ensures \result === (c.deleted ? c : { ...c, text, textClock: clock, textActor: actor })` → emitted directly as `pure def changeText(...)`.
- **Path B — Verified Structural List Folds (requires `--bodies`):**
  If there is no definitional contract, the emitter checks whether `fn`’s TypeScript body matches one of five exact, strictly verified structural recursion schemas—and rejects (fails closed) if *any* argument, base case, or variable reference deviates:
  1. **List-sum fold** (`countFree`, `countHeldBy`, `countVotesFor`, `sumActiveVotes`): base `xs.length === 0 => base`, recursive step `term(xs[0]) + fn(xs.slice(1), unchanged...)` → `xs.foldl(base, (_acc, _el) => _acc + term)`.
  2. **First-match scan** (`firstActiveChoice`): base `xs.length === 0 => base`, `if (cond(h)) return val(h); return fn(xs.slice(1), unchanged...)` → `xs.foldl({ _found: false, _val: base }, (_acc, h) => if (_acc._found) _acc else if (cond) { _found: true, _val: val } else _acc)._val` (unconditionally sound even if `val` can equal `base`).
  3. **Repeat-list constructor** (`makeFreeSeats`, `repeatVal`): base `n === 0 => []`, recursive step `[elem, ...fn(n - 1, unchanged...)]` (where `elem` doesn’t depend on `n`) → `(if (n <= 0) [] else range(0, n).foldl([], (_acc, _i) => _acc.append(elem)))`.
  4. **Structural list map** (`confirmSeats`, `releaseSeats`, `reclaimExpired`): base `xs.length === 0 => []`, `const h = xs[0]; const rest = fn(xs.slice(1), unchanged...)`, pure element branches returning `[expr(h), ...rest]` → `xs.foldl([], (_acc, h) => _acc.append(...))`.
  5. **Index-range slice update** (`holdBlock`): base `xs.length === 0 => []`, `start === 0` replaces `k` elements with constant `newElem` via `fn(xs.slice(1), 0, k - 1, unchanged...)`, else preserves `xs[0]` via `fn(xs.slice(1), start - 1, k, unchanged...)` → `range(0, xs.length()).foldl([], ...)`.

If a function matches neither Path A nor Path B (e.g., `mergeCell` or recursive `lookup`/`merge` in Folio, or `findContiguous` in Quintet), no body-based `pure def` is emitted.

### 3. Postcondition Relation: `fn_ensures(model_..., p1, ..., pn, res): bool`
Emitted whenever `fn` has one or more `//@ ensures` clauses, binding `\result` to a capture-free result name (`res`, or `_res` / `_res0` / … if `res` collides with any parameter or quantifier binder) and conjoining all clauses in order with `and`.

Every `fn_ensures` unconditionally guards candidate-dependent and control-dependent partial operations (independent of whether `fn_valid` or `--candidates` is requested), threading control dependence across clauses: array indexing (`0 <= i and i < xs.length()`), `Map.get` (`k.in(m.keys())`), integer division/modulo (`b != 0`), and speculative calls (checking argument definedness, then **all** implicit `nat` parameter constraints, then explicit `callee_requires`). Unconditional input-only subexpressions are left untouched under input assumptions.

### 4. Bounded Nondeterministic Oracle: `fn_valid(model_..., p1, ..., pn): Set[R]`
When `R` is `bool` (domain `Set(true, false)`) or `int`/`nat` and `fn`’s ordered `//@ ensures` clauses bound `\result` into a finite integer set `D` (including upper-only `nat` bounds like `\result <= n`, multi-clause bounds, capped ranges refined by later exact values / collections / tight disjunctions, and preceded or conditional partial domains lowered under full definedness as `if (wf(P) and P and wf(D)) D else Set()`, while leaving an unconditional first-clause domain unguarded to match `_ensures` clause 0 and declining unguarded partial disjunction branches):

```quint
pure def findContiguous_valid(seats: List[Seat], k: int): Set[int] =
  Set((-1)).union(0.to(seats.length() - k)).filter(_r => findContiguous_ensures(seats, k, _r))
```

For fixed interpretations of all referenced functions, `fn_valid` enumerates **every return value permitted by `fn`'s LemmaScript contract**. For functions returning `nat`, `fn_valid` filters candidates with `(0 <= _r) and fn_ensures(..., _r)` (while raw `fn_requires` and `fn_ensures` translate only the explicit `//@ requires` / `//@ ensures` clauses without injecting implicit `>= 0` conjuncts). The existence of a scalar definition for `fn` (e.g., from a recognized structural fold) does not restrict `fn_valid` to `fn`'s actual return value.
- In a Quint action, `nondet start = findContiguous_valid(seats, k).oneOf()` lets the model checker choose *any* contract-admitted return value. If you delete a critical `//@ ensures` clause (such as completeness), `findContiguous_valid` widens to include bad answers (like `-1` when seats are free), and Quint immediately violates the system invariant.

### 5. Parameterized Calls to Abstract or Unlowered Pure Functions (`model_<fn>`)
If a pure `//@ extern` function or an unlowered pure local function with an emitted contract (`fn_ensures`, `isPure !== false`) is referenced as a value by another emitted definition (for example, `pickNextWaitlisted_ensures` calling `findContiguous`, or `delta` calling an underspecified `pick`), the emitter does **not** synthesize an arbitrary selector via `.fold(-1, ...)`. Instead:

- Every emitted definition that calls `callee` directly or transitively receives a typed interpretation parameter `model_<callee>` (a value `R` for 0-ary callees, or `(T1, ..., Tk) => R` otherwise).
- All occurrences of `callee` within a caller share the same `model_<callee>` parameter, preserving purity and congruence (e.g., `pick(n) - pick(n)` always equals `0` for every pure interpretation).
- The `emitted.parameters` map on `QuintEmitResult` (and in `--manifest` JSON) records the sorted list of parameterized dependencies for every emitted definition that requires them.
- The Quint protocol decides how to instantiate `model_<callee>`: supply a concrete policy and check it against `callee_valid`/`callee_ensures`, reuse an action's nondeterministic pick, or explore all admissible finite function tables at initialization.
- Unlowered local functions with **no** contract, and impure local functions (`isPure === false`, e.g., `//@ havoc`), still fail strict emission with a diagnostic naming the callee.
- During `mutate`, if dropping a clause silently rebinds a definition's interpretation parameters to different callees of the same arity, `mutate` classifies the mutant as `typecheck-error` rather than letting the protocol pass the wrong interpretation.

---

## 5. Structured Outputs and Candidate Generation (`--candidates`)

For **scalar** returns (`bool` or bounded `int`), `fn_valid` is synthesized automatically from the `//@ ensures` bounds.

For **structured record or list** returns (such as Folio’s `mergeCell(a: Cell, b: Cell): Cell`), the emitter cannot blindly enumerate all infinite values of the type. By default, it exports only `mergeCell_ensures(a, b, res): bool`, and a protocol spec can supply its own finite candidate domain `U(a, b)` filtered through `mergeCell_ensures`.

### Opt-In Record Candidates (`--candidates`)

Pass `--candidates=<fn1,fn2>` to `emit`, `check`, or `mutate` (or `candidates: [...]` in `QuintEmitOptions` / `MutateContractsOptions`) to generate finite candidate helpers for selected record-returning functions. For example, running with `--candidates=mergeCell` adds these two helpers to `core.contracts.qnt` (leaving unflagged output unchanged):

```quint
pure def mergeCell_universe(a: Cell, b: Cell): Set[Cell] = { ... }

pure def mergeCell_candidates(a: Cell, b: Cell): Set[Cell] =
  mergeCell_universe(a, b).filter(_r => mergeCell_ensures(a, b, _r))
```

- **Requirements (v1):** flat, non-empty record of `bool`, `int`/`nat` (including `bigint`), and plain `string` (no string unions, optional fields, nested records, or collections); local function (not `//@ extern`) inside `--include` closure; exactly one unconditional `\result.field === expr` (or `==`, either side) per field with no `\result` on the RHS. Whole-record equalities (`\result === { ... }`) are rejected; extra relational clauses remain in `<fn>_ensures`. Zero-arg functions emit `pure val` when they take no `model_<callee>` parameters (and `pure def` otherwise).
- **Trial universe & parameterized calls:** starts from the exact per-field record plus same-type input record parameters, then varies one field at a time across input fields and `false`/`true`, `0` and `current ± 1` (filtered to `>= 0` for `nat` fields), or `""` and `"__other__"`. If defining field equalities or extra `ensures` clauses call an abstract or unlowered pure function, `<fn>_universe` and `<fn>_candidates` receive the corresponding `model_<callee>` interpretation parameters (recorded in `emitted.parameters`). No default selector `<fn>` is emitted, and callers keep `<fn>_requires` explicit.
- **Mutation freezing:** `mutate` freezes `<fn>_universe` from the original contract and filters with the mutated `<fn>_ensures`. A frozen `<fn>_universe` retains its baseline `model_<callee>` parameters even when a mutated `<fn>_ensures` drops its reference to `callee`. If a mutation removes or changes any direct or transitive helper dependency of `<fn>_universe`—or changes `<fn>_universe`’s interpretation parameter list (for example, downgrading a lowered helper into an unlowered parameterized function)—`mutate` reports `emit-error`.
- **Manifest and strictness:** `--manifest` includes `emitted.candidates` only when used. Unsupported requests, missing helper dependencies, and name collisions fail closed.
- **Finite-sample caveat:** `_candidates` is a finite sample, not an exhaustive oracle like `_valid`; keep an invariant like `candidates(...).size() > 0` so an empty set cannot silently disable `oneOf()`.

For structured outputs outside this subset (such as discriminated unions or records with list fields), supply a handwritten candidate domain `U(...)` filtered by `<fn>_ensures`, keeping `U` broad enough not to mask contract mutations.

---

## 6. Explaining Surviving Mutations (`mutate --explain`)

A `survived` mutation has two very different explanations:
1. The simulator **never tried an input** where removing the clause changed the contract’s answer.
2. The simulator **did** hit an input where the mutated contract allowed a different answer (for example, `Set(true)` instead of `Set(false)`), yet the system invariant still passed.

Pass `--explain` (or `explain: true` in `MutateContractsOptions`) to distinguish these cases for surviving Boolean `_valid` helpers after the normal mutation run completes:

- **Scope (v1):** TypeScript simulator (`--mode=simulate`, `backend: "typescript"`) and Boolean `_valid` helpers (`<fn>_valid`), including parameterized Boolean helpers that take `model_<callee>` interpretations.
- **Mechanism:** each supported survivor is re-run in a separate temporary sandbox with the exact same seed and bounds (`maxSamples`, `maxSteps`). The probe wraps `<fn>_valid` to compare the original and mutated `Set[bool]` answer sets on every evaluation (applying the same candidate well-formedness guards to both, and threading any `model_<callee>` parameters through the probe helpers), logging the first differing value-argument tuple (omitting function-typed `model_*` parameters) and both answer sets via `q::debug` while returning the mutated answer set unchanged. Diagnostic probing never alters mutation verdicts or exit codes; probe failures (including I/O errors) degrade cleanly to `unavailable`.
- **Output (`explanation` in JSON and CLI):** omitted when `--explain` is not enabled; present on each `survived` result when enabled, with run `bounds` and one of three kinds:
  - `difference` — captures `helper` (`<fn>_valid`) and the first `witness` (`args`, `originalAnswers`, `mutatedAnswers`, `originalSet`, `mutatedSet`).
  - `none-observed` — no differing call to `<fn>_valid` was seen within the simulation budget.
  - `unavailable` — unsupported helper/mode (for example, non-Boolean or record helpers), failed probe, or unreadable output.
- **Interpretation caveats:** a disabled Quint action can still evaluate a helper, so `difference` establishes only what `<fn>_valid` returned on those arguments (not that the transition was taken). Likewise, `none-observed` covers only calls to `<fn>_valid`—silence can mean a missing generator input, an unused `<fn>_valid` oracle (e.g., if the spec calls the pure helper `<fn>` directly instead of `<fn>_valid`), or a genuinely redundant clause.

---

## 7. Strictness and Failure Semantics

Emission is **strict by default**:
- Any `//@ requires` or `//@ ensures` clause containing an unsupported construct (unbounded quantifier, `real` arithmetic, unsupported type, unsupported operator) produces a structured `QuintDiagnostic` and fails with `QuintEmitError` instead of silently emitting a comment.
- Any emitted contract that calls another local function in the same TypeScript file which is impure (`//@ havoc`) or has neither a non-recursive Quint lowering nor an emitted contract fails immediately with a diagnostic naming the callee.
- On CLI emission or `quint typecheck` failure, any pre-existing stale `.contracts.qnt` file is removed so downstream `quint run` commands can never silently validate against stale contracts.
- Pass `--allow-omitted` only when you explicitly want a best-effort preview while debugging.

---

## 8. End-to-End Examples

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

### Parameterized Call to an Unlowered Search (Quintet’s `pickNextWaitlisted`)

Because `findContiguous` is unlowered, `pickNextWaitlisted` receives an explicit `model_findContiguous` parameter alongside short-circuit bounds guards on candidate indexing:

```quint
pure def pickNextWaitlisted_ensures(model_findContiguous: (List[Seat], int) => int, seats: List[Seat], waitlist: List[WaitEntry], res: int): bool =
  (((res == (-1)) or ((0 <= res) and (res < waitlist.length())))) and
  (((res >= 0) implies ((0 <= res) and (res < waitlist.length()))) and (((res >= 0) implies (model_findContiguous(seats, waitlist[res].partySize) >= 0)))) and
  ...

pure def pickNextWaitlisted_valid(model_findContiguous: (List[Seat], int) => int, seats: List[Seat], waitlist: List[WaitEntry]): Set[int] =
  Set((-1)).union(waitlist.indices()).filter(_r => pickNextWaitlisted_ensures(model_findContiguous, seats, waitlist, _r))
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

## 9. Simulation vs. Exhaustive Verification (`quint verify`)

Generated `.contracts.qnt` modules work with Quint's simulator (`quint run`), its unit-test runner (`quint test`), and its exhaustive model-checking front-end (`lemmascript-quint verify` / `quint verify`):

- **TLC (`--verifier=tlc`):** Explicit-state exhaustive model checking over finite-state protocol modules (e.g., Runoff's `runoff_exhaustive` proves all 20,561 transitions / 1,539 distinct states in ~1.2 s). Supports dynamic ranges such as `0.to(res - 1)` from leftmost-uniqueness contracts.
- **Apalache (`--verifier=apalache`):** Symbolic SMT bounded model checking. Emitting `xs.indices()` for `0 <= i && i < xs.length` avoids Apalache's constant-range restriction on array scans, though contracts containing symbolic upper bounds like `0.to(res - 1)` currently require TLC rather than Apalache.

