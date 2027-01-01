# Definedness and Finite Domains in Quint

[DESIGN_BINDING.md](DESIGN_BINDING.md) separates binder identity from rendering.
This design separates two remaining concerns in [src/emit.ts](src/emit.ts) into
two small modules — [src/definedness.ts](src/definedness.ts) and
[src/enumeration.ts](src/enumeration.ts):

1. **Definedness:** when is an expression safe to evaluate?
2. **Enumeration:** which finite set `D` must Quint construct to evaluate it faithfully?

---

## Why this is tricky: three concrete failure modes

LemmaScript contracts are **ordered, short-circuit, and unbounded** (`A && B`
never evaluates `B` when `A` is false). Quint is **set-based and finite**:
`D.forall(...)`, `D.filter(...)`, and `D1.union(D2)` must *construct* the
finite set `D` upfront before evaluating the body. Pulling `D` out of an
ordered formula can break soundness in two distinct ways — **hiding an
undefined read outside `D`**, or **crashing while constructing `D`**.

### 1. Hiding an error outside `D` (quantifiers vs. `_valid`)

Compare the same constraint `xs[i] > 0 && 0 <= i && i < xs.length` in two
positions on `xs = []`:

```ts
// As a quantifier (MUST REJECT):
//@ ensures \result ==> forall(i, xs[i] > 0 && 0 <= i && i < xs.length ==> xs[i] < 10)

// As a result constraint (OK for _valid):
//@ ensures xs[\result] > 0
//@ ensures 0 <= \result && \result < xs.length
```

- **In the quantifier:** in LemmaScript `forall(i, ...)` ranges over *all*
  integers `i`, so on `xs = []` even `i = 0` evaluates `xs[0]` *before*
  checking `0 <= i && i < xs.length` — making the spec ill-defined, not
  vacuously true. If we skip `xs[i] > 0` and extract `D = xs.indices() = Set()`,
  Quint evaluates `Set().forall(...)` as vacuously `true`, returning
  `check_valid([]) == Set(false, true)` and hiding the out-of-bounds read
  (reproduced on `main` `287c9ec`). **We must reject this quantifier.**
- **In `_valid`:** extracting `D = xs.indices() = Set()` *is* sound. No
  integer outside `[0, xs.length)` could satisfy the second clause anyway, and
  `_valid` filters every candidate in `D` through the complete ordered
  `_ensures`. On `xs = []`, `_valid([])` returns `Set()`, admitting nothing.

### 2. Jumping a guard over a partial conjunct (prefix factoring)

```ts
//@ ensures \result ==> forall(i, i !== skip && xs[0] > 0 && xs.length > 0 && i === firstOf(xs) ==> i > 0)
```

`xs[0] > 0` cannot move ahead of `i !== skip` because it is partial. If the
later `xs.length > 0` moves ahead of `xs[0] > 0` into the quantifier prefix,
then on `xs = []` the prefix `xs.length > 0` short-circuits to `false` and
never evaluates `xs[0] > 0` — hiding an out-of-bounds read. Moving a later
binder-free conjunct forward is only sound when both it and **every** conjunct
it crosses (including previously unfactored binder-free conjuncts) are total.

### 3. Crashing while constructing a speculative union branch

```ts
//@ ensures \result === 0 || (flag && \result === xs[0])
```

On `(xs = [], flag = true)`, `\result = 0` satisfies the first branch and
short-circuits `||`, so `xs[0]` is never read and `0` is a valid answer. Yet
`flag` is total and `true`, so constructing
`Set(0).union(if (flag) Set(xs[0]) else Set())` evaluates `xs[0]` and crashes
(reproduced in both Quint simulators). A total prefix alone does not justify
evaluating a partial domain inside a union.

---

## Two obligations

Assume well-typed inputs satisfying the function's preconditions and fixed
interpretations that respect their contracts. A speculative candidate result
may still make a postcondition undefined.

| Consumer | What a finite set `D` must guarantee | On failure |
|---|---|---|
| `f_valid(x)` | Every admissible result belongs to `D`. Filter `D` by the result type (`>= 0` for `nat`) and the full ordered `f_ensures(x, r)`. | Omit `f_valid` (keep `f_ensures`). |
| `forall(v, G ==> P)` and `exists(v, G)` | For every value of `v`'s source type outside `D`, `G` must be **defined and false**. Preserve ordered evaluation inside `D`. | Emit a strict error diagnostic. |

In both cases, constructing `D` itself must never crash whenever it is evaluated.

---

## 1. Definedness algebra (`src/definedness.ts`)

Lower each `TExpr` **once** per lexical scope and evaluation context
`ctx = { untrusted: ReadonlySet<string>, controlDep: boolean, knownInBounds?: ReadonlyMap<number, QExpr> }`, returning a
`LoweredExpr` that is reused for the value, its definedness guard, and any
extracted domain (keeping binder identities distinct between `_ensures` and
`_valid`):

```ts
export interface LoweredExpr {
  readonly expr: QExpr;      // lowered Quint IR expression
  readonly wf: QExpr | null; // ordered McCarthy guard under `ctx`
  readonly isTotal: boolean; // conservative syntactic totality (false if ANY partial op appears)
  readonly untrusted: boolean; // true iff `e` depends on any binder in `ctx.untrusted`
}
```

The same lowering pass runs in three contexts:
- **Trusted** (`untrusted: ∅, controlDep: false`): `requires`, pure helpers, folds — emits no guards.
- **Speculative** (`untrusted: {"\\result"}, controlDep: false`): **always** used for `_ensures`.
- **Full** (`untrusted: ∅, controlDep: true`): used when constructing speculative `_valid` domain branches (recording any extra `callee_requires` dependencies on `_valid`, never polluting `_ensures`).

### Compositional rules

- **Children before parent:**
  - Eager ops (`+`, `-`, `*`, comparisons, `<==>` (`iff`), unary ops, literals,
    projections, `in`, `set.has`, `map.has`, `map.keys`, `array.includes`):
    lower all children under `ctx`; `wf = and(wf_1, ..., wf_k)`. Keeping `iff`
    eager matches both Quint evaluators.
  - Short-circuit binary ops (`&&`, `==>`, `||`): lower `left` under `ctx`,
    then `right` under `controlDep || left.untrusted`. Guard `right.wf` by
    `left.expr implies right.wf` (for `&&`, `==>`) or `left.expr or right.wf`
    (for `||`), eliding `right.wf` when it matches `left.wf` (or `left.expr`
    for `&&`/`==>`) by exact IR equality.
  - Conditional (`c ? t : e`): lower `t`, `e` under `controlDep || c.untrusted`;
    guard by `if (c.expr) (t.wf ?? true) else (e.wf ?? true)` (or `t.wf` directly
    when both branches have identical `wf`).
- **Partial operations** (all set `isTotal = false`; guard fires iff
  `ctx.controlDep` or an operand is `untrusted`):
  - `arr[i]` → `(0 <= i) and (i < arr.length())` (elided when `i` is a binder
    recorded in `ctx.knownInBounds` for an exact IR match on `arr`)
  - `m.get(k)` → `(k).in(m.keys())`
  - `a / b`, `a % b` → `b != 0`
  - `callee(a_1, ..., a_k)` → once the call is speculative
    (`ctx.controlDep || any a_j.untrusted`), check in order:
    1. argument definedness (`a_j.wf`),
    2. **all** implicit `nat` parameter constraints of `callee` (recursively
       through records, tuples, unions, aliases, and collections),
    3. explicit `callee_requires(model_..., a_1, ..., a_k)` when `callee` has
       `requires`.
    Unconditional input-only calls (e.g. `firstIsPos`'s `readAt(xs, 0)`) remain
    untouched under input assumptions.
- **Always guard `_ensures` as one ordered conjunction:**
  Thread `controlDep` left-to-right across `//@ ensures` clauses `E_0, ..., E_{m-1}`
  and emit each clause `k` as `wf_k ? (wf_k and (E_k)) : (E_k)`. Because Quint
  `and` is lazy, this is evaluation-equivalent to `wf(E) and E` while evaluating
  each `E_k` once and keeping the 1-to-1 clause layout used by `mutate.ts`.
  Whether `_valid` or `--candidates` is requested has **zero** effect on `_ensures`.

---

## 2. Enumeration algebra (`src/enumeration.ts`)

Domain planning consumes a conjunction or disjunction and produces a `DomainPlan`
whose `prefix` and `domain` are already-lowered `LoweredExpr`s (no second
traversal over `domainSources`):

```ts
export interface DomainPlan {
  readonly prefix: readonly LoweredExpr[]; // v-free guards factored ahead of domain (in order)
  readonly domain: LoweredExpr;            // finite Set[T] for v, safe under `prefix`
  readonly residual: readonly TExpr[];     // unabsorbed conjuncts in original relative order
  readonly nonNegativeGuaranteed: boolean; // true for `xs.indices()` or `0.to(...)`
  readonly indicesOf?: QExpr;              // `arr` when domain is `arr.indices()`, feeds `knownInBounds`
}
```

### Three-stage pipeline

`src/enumeration.ts` separates finite-domain planning into three explicit stages
over a pure AST intermediate plan (`RawPlan`, with zero lowering before Stage 3):

```text
TExprs ──► Stage 1: translate() ──► RawPlan ──► Stage 2: optimizePlan() ──► RawPlan ──► Stage 3: emitPlan() ──► DomainPlan
            (pure AST, stops on        │         (optional, total: O1–O5)     │          (single ops.lower
             first safe cover)         └─────── optimizeDomains: false ───────┘           pass -> QExpr)
```

1. **Stage 1 — Reference translation (`translateConjunction` / `translateDisjunction`):**
   - **Prefix factoring:** leading `v`-free conjuncts move to `prefix` in order
     (even if partial, since they cross nothing). Once any conjunct stays
     unfactored, a later `v`-free conjunct moves to `prefix` only if both it and
     **every** unfactored conjunct crossed so far are syntactically total.
   - **Boolean quantifier binders (`v: boolean`):** handled directly in
     `src/emit.ts` over `Set(true, false)` (total and exact, keeping the full
     guard/body in place; avoids losing valid results on
     `exists(b: boolean, flags.has(b) || (flag && b === xs[0]))` when
     `flags = {false, true}`).
   - **First-cover scan:** scan `r_0, ..., r_{p-1}` left-to-right, enforcing
     Obligation 2 and partial-hoisting safety, and **stop immediately** upon
     finding the first safe finite cover — a point equality (`v === E`),
     collection membership (`v in C` / `.has` / `.includes`), a valid
     disjunction cover (including exact-prefix tracking), or a `[lo, hi]`
     interval (`lo && hi`, or `hi` alone for `v: nat` via intrinsic zero).
2. **Stage 2 — Domain optimization (`optimizePlan`, pure `RawPlan -> RawPlan`, toggleable internally via `optimizeDomains`):**
   Exclusively replaces an already-correct finite `range` with a cheaper
   equivalent domain when the selected bounds account for all earlier unfactored
   tests (`r_0` or `r_0, r_1`) and have total endpoints, keeping the original
   comparisons as residual filters whenever the domain changes shape:
   - **O1 (narrow implicit `nat` lower bound):** `r <= n && n <= r` → `n.to(n)`
     when the lower endpoint is total and overflow-free (unless already
     `arr.indices()`).
   - **O2 (upgrade numeric cap to `arr.indices()`):** unshifted `[0, cap]` +
     adjacent `v < arr.length` → `arr.indices()`.
   - **O3 (range → adjacent point):** overflow-free total point; shifted `nat`
     overflow-free point (leaving `0` unscreened and screening nonzero points
     with `k < 0 || (n >= 0 && v <= n - k)` so residual `v + k` cannot overflow
     at `i64::MAX`); or for an unconditional, unshifted range, a computed total
     point (or partial `_valid` point such as `helper(x)`, `a % b`, `xs[0]`)
     guarded by the overflow-safe non-emptiness test (e.g.
     `i: nat, i < n && i === n - 1` → `if (0 < n) Set(n - 1) else Set()`).
   - **O4 / O5 (range → adjacent overflow-free union or membership):** unshifted
     non-indices numeric cap + adjacent total overflow-free union or collection
     membership (`i: nat, i <= N && s.has(i)` → `s`). Skips speculative
     arithmetic inside unions so `0 <= i && i <= 0 && (i === 0 || i === k * k)`
     keeps the interval and short-circuits before `k * k`.
3. **Stage 3 — Emission (`emitPlan`, single lowering pass):**
   Lowers the selected `RawPlan` once into `DomainPlan`: canonical
   `arr.indices()` (with `indicesOf`) for `[0, arr.length)`, `nonNegativeGuaranteed`
   derived from the final domain, overflow-safe strict and shifted range IR
   (`if (lo < hi) ... else Set()`; folding strictness into negative offsets and
   checking `hi >= 0 || (lo < 0 && k <= hi - lo)` for nonnegative offsets so
   empty ranges at `i64::MIN`/`MAX` never overflow in Rust), exact-prefix
   quantifier disjunction guards, and `TRUSTED_CTX` vs. `FULL_WF_CTX` `_valid`
   guarding. Because Stages 1–2 never call `ops.lower`, discarded tentative
   bounds never emit unused references. Intersect every quantifier domain with
   `v`'s recursive `nat` type invariant (eliding the scalar filter when
   `nonNegativeGuaranteed` is true).

### Two separate positional checks

1. **Construction safety (per partial source at index `k`):** consider **all**
   prior conjuncts `r_0 .. r_{k-1}`, including earlier endpoints. A partial
   source may lift past them only if `k = 0`, or `k = 1` and `r_0` is a single
   total one-sided bound that some value of `v`'s type always satisfies
   (`lo <= v` / `lo < v` for `int`/`nat`; `v <= hi` / `v < hi` for `int` only,
   since `i < 0` excludes every `nat`).
   - *Example:* for `i: nat` in `i < n && xs[0] <= i`, `i < n` already
     completes `[0, n)` and leaves `xs[0] <= i` residual, so `n = 0` never
     reads `xs[0]`.
2. **Excluded-value definedness (quantifiers only, up to `maxIdx`):** every
   *residual* (unchosen) conjunct before the last selected bound must be total.
   - *Example:* in `xs.length > 0 && xs[0] <= i && i !== skip && i < n`,
     `xs.length > 0` factors to `prefix`, guarded `xs[0] <= i` stays at index 0
     (chosen), and only the total upper bound `i < n` crosses total `i !== skip`.

### Quantifier definedness rule

For prefix `P`, domain `D`, and remaining body `B` (residual conjuncts plus
`forall`'s conclusion), propagate control dependence across all three stages:

```text
domainControl = ctx.controlDep || P.untrusted
bodyControl   = domainControl || D.untrusted
wf            = wf(P) and (P implies (wf(D) and D.forall(v => wf(B(v)))))
```

- Definedness is **universal** even for `exists`.
- Inside `D`, earlier residual conjuncts control later residual conjuncts and
  (for `forall`) the conclusion.
- Both `P.untrusted` and `D.untrusted` induce `controlDep` into `B(v)` even
  when `B` never mentions `v`:
  - `forall(i, \result && i === 0 ==> xs[0] > 0)` on `[]` accepts `false` and
    rejects `true` without reading `xs`.
  - `forall(i, 0 <= i && i < \result ==> xs[0] > 0)` on `[]` accepts `0`
    (`D = Set()`) and rejects `1` (`wf(xs[0]) = false`) without reading `xs`.

### Disjunctions (`B_1 || ... || B_k`)

A union evaluates every operand, whereas `||` may short-circuit an entire branch.

For optional guards, `P_lead` contains only the initial sequence of binder-free
tests safe to evaluate before earlier alternatives. Stop at the first test
that could overflow or call an opaque helper. The initial result prefix already
runs unconditionally in the source. Preserve required guards in full.

For example, in `r === 0 || (k * k > 0 && r === n + 1)` with `n = -1`, both
branches contribute only `0`. Testing `k * k` while building the second set
could overflow even though filtering `0` skips that branch.

- **Results (`_valid`):**
  - Prefer an unconditional total cover whenever a branch's domain `D` is both
    total and overflow-free to construct (leaving unnecessary branch tests in
    `_ensures`).
    *Example:* `r === 0 || (xs[0] > 0 && r === 1)` uses `{0, 1}` and lets the
    ordered `_ensures` filter return `{0}` on `[]`.
  - Guard every **preceded or conditional** partial `_valid` domain under full
    definedness (`controlDep: true`) as `if (wf(P) and P and wf(D)) D else Set()`
    in that order. On failure, only that branch contributes `Set()`.
    *Example:* `r === 0 || (flag && r === xs[0])` returns `{0}` on `([], true)`
    without crashing.
  - Guard any **non-overflow-free** total `_valid` domain (such as `Set(k * k)`
    or a shifted range) with its leading `v`-free prefix `P_lead` — lowered
    under `TRUSTED_CTX` when `P_lead` is at the very start of `_ensures` (so it
    matches `_ensures` without leaking `model_*` parameters), and under
    `FULL_WF_CTX` otherwise.
    *Example:* `(flag && r === k * k) || r === 0` returns `{0}` on
    `(false, 4000000000)` without overflowing in Rust.
  - Leave an **unconditional** first-clause `_valid` domain (`P` empty,
    non-disjunction, partial source at index 0, e.g. `requires xs.length > 0;
    ensures \result === xs[0]`) unguarded under `TRUSTED_CTX`: every candidate
    in `_ensures` clause 0 evaluates it unconditionally under `controlDep: false`,
    so keeping `_valid` unguarded matches `_ensures` and surfaces precondition
    violations rather than silently disabling `oneOf()` with `Set()`.
  - Keep declining unguarded partial disjunction branches (`P` empty inside
    `||`) when no independent safe cover is available (omit `_valid`).
- **Quantifiers:**
  - Require every branch of a non-`bool` quantifier disjunction to have a
    **total** domain `D` and **total** prefix `P` (failing closed on partial
    domains inside quantifier disjunctions, since partial hoisting would need
    reachability across all earlier branches and outer bounds).
  - Decouple **branch-construction safety** from **exactness**: guard an exact
    branch (`residual` empty) with its full factored prefix `P`, and guard a
    non-exact branch whose domain `D` is not overflow-free to construct with
    its leading `v`-free prefix `P_lead` (`if (P_lead) D else Set()`), while
    still retaining the original disjunction in `residual` unless every branch
    has empty residual.
    *Example:* `exists(i, (flag && i === k * k && i > 0) || i === 0)` skips
    constructing `Set(k * k)` on `(false, 4000000000)`.

---

## 3. Cross-backend arithmetic and safe folds

- **Truncating signed `/` and `%`:** LemmaScript uses JS truncating signed `%`
  and `bigint /` (`JSRem` / `JSTruncDiv` in Dafny, `Int.tmod` / `Int.tdiv` in
  Lean). In Quint `0.32.0`, native `-5 / 2 == -2` and `-5 % 2 == -1` pass in
  TypeScript and Rust but **fail in TLC and Apalache**. Real division remains
  rejected; integer `/` and `%` lower to collision-free module-local helpers
  (allocated from stable module symbols, emitted on demand, and preserved
  whenever a frozen `--candidates` universe references them) using non-positive
  magnitudes (`na <= 0`, `nb < 0`) so `i64::MIN` (`-2^63`) never overflows
  negation in Quint's Rust simulator while native `/` and `%` still receive
  strictly positive operands `(nb - na)` and `(-nb)` for TLC and Apalache:
  ```quint
  pure def __lsq_truncDiv(a: int, b: int): int = {
    val na = if (a > 0) (-a) else a
    val nb = if (b > 0) (-b) else b
    if (na > nb) 0 else if ((nb != 0) and (na == nb)) (if ((a < 0) != (b < 0)) (-1) else 1) else {
      val q1 = (nb - na) / (-nb)
      if ((a < 0) != (b < 0)) ((-1) - q1) else (1 + q1)
    }
  }

  pure def __lsq_truncMod(a: int, b: int): int = {
    val na = if (a > 0) (-a) else a
    val nb = if (b > 0) (-b) else b
    if (na > nb) a else if ((nb != 0) and (na == nb)) 0 else {
      val r = (nb - na) % (-nb)
      if (a < 0) (-r) else r
    }
  }
  ```
- **Safe `repeatList` fold:** `tryEmitRepeatList` emits
  `if (n <= 0) [] else range(0, n).foldl([], ...)` because `range(0, n)` for
  `n < 0` is Quint UB and counts backwards (`[0]`) in Quint's TS simulator.

---

## Verification checks

1. **Obligation 2 rejections:** `xs[i] > 0 && 0 <= i && i < xs.length`,
   `0 <= i && xs[i] > 0 && i < xs.length`, prefix crossing unfactored partial
   `i !== skip && xs[0] > 0 && xs.length > 0 && i === firstOf(xs)`, partial
   quantifier disjunction `(xs.length > 0 && i === xs[0]) || i === 5`, and
   non-total branch prefix `i === 5 || (xs[0] > 0 && 0 <= i && i < xs.length)`
   all fail closed.
2. **Obligation 1 vs. 2, booleans, and disjunctions:** multi-clause guarded
   `_valid`, preceded empty-prefix partial `0 <= r && r === xs[0]` → `Set()` on
   `[]`, unconditional first-clause `requires xs.length > 0; ensures \result === xs[0]`
   raising a runtime error on `[]` (not masked as `Set()`),
   `r === 0 || (flag && r === xs[0])` on `([], true)` → `Set(0)`,
   `r === 0 || (xs[0] > 0 && r === 1)` on `[]` → `Set(0)`,
   `guardedChoice_valid`, `exists(b: boolean, flags.has(b) || (flag && b === xs[0]))`
   on `({false, true}, true, [])` → `Set(false, true)`, and
   `xs.length > 0 && xs[0] <= i && i !== skip && i < n` execute cleanly;
   unguarded partial `_valid` disjunction branches still fail closed.
3. **Definedness invariants:** `_ensures` is byte-identical with and without
   `--candidates`; non-`_valid` record/list `_ensures` safely reject bad
   candidates; cross-clause control dependence (`\result` then `xs[0] > 0`);
   speculative call with mixed trusted/untrusted arguments checks all `nat`
   params before `callee_requires` while input-only `firstIsPos` stays untouched;
   `forall(i, \result && i === 0 ==> xs[0] > 0)` and
   `forall(i, 0 <= i && i < \result ==> xs[0] > 0)` on `[]` avoid reading `xs`;
   `repeatVal(-1, v) == []`.
4. **Intrinsic `nat`, capped-range refinement & overflow-safe bounds:**
   upper-only `nat` bounds (including `v + k <= hi` with negative `k`),
   `i: nat` in `i < n && xs[0] <= i` at `n = 0` on `[]`, capped ranges refined
   by later exact values (`0 <= r <= 1000000` + `r === a + b`), collection
   membership (`i: nat, i <= N && s.has(i)`), `arr.indices()`, and safe unions
   (`r === -1 || (0 <= r && r < xs.length)`), guarded computed points
   (`lastIndex`), skipped arithmetic in disjunctions, nested `nat` aliases/collections,
   `i64::MIN`/`MAX` shifted and strict bound matrix, and discarded tentative
   bounds not leaking `model_*` interpretation parameters.
5. **Cross-backend `/` and `%`:** all sign combinations (`±5 / ±2`, `±5 % ±2`,
   `i64::MIN` boundaries, `0 / 0` and `0 % 0` mutation runtime-error
   preservation, plus frozen `--candidates` universe stability across
   string-literal mutations) verified on TypeScript, Rust, TLC, and Apalache.
6. **Existing suite + case studies:** differential, hygiene, interpretation,
   candidate (including primitive-alias record fields), mutation, and
   Folio / Quintet / Baton / Runoff + extra case studies pass cleanly.
