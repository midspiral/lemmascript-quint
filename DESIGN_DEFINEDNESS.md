# Definedness and Enumeration in Quint Contract Emission

Design for separating definedness guarding and finite-domain enumeration from expression lowering and rendering in `lemmascript-quint`, continuing the decomposition started in [DESIGN_BINDING.md](DESIGN_BINDING.md).

## The problem

With lexical binding isolated in [src/quint-ir.ts](src/quint-ir.ts), [src/emit.ts](src/emit.ts) still couples definedness and enumeration across four overlapping `TExpr` traversals (`emitExpr`, `candidateGuard`, `extractIntDomain`/`extractCollectionDomain`, and `extractResultDomain`). That coupling causes five concrete soundness and cross-backend bugs on `main` (`287c9ec`):

1. **Quantifier enumeration can hide an earlier partial operation.** Reproduced on `main`:
   ```ts
   export function check(xs: number[]): boolean {
     //@ ensures \result ==> forall(i, xs[i] > 0 && 0 <= i && i < xs.length ==> xs[i] < 10)
     return false;
   }
   ```
   Both Quint simulators return `check_valid([]) == Set(false, true)`. `extractIntDomain` skips `xs[i] > 0` and extracts the total domain `xs.indices()`, which is empty on `[]` — so neither the emitted quantifier nor its definedness check ever sees the out-of-bounds `xs[i]` that preceded the bounds.

2. **Prefix factoring must check every conjunct it crosses.** In:
   ```ts
   forall(i, i !== skip && xs[0] > 0 && xs.length > 0 && i === firstOf(xs) ==> i > 0)
   ```
   `xs[0] > 0` cannot move ahead of `i !== skip` because it is partial; if `xs.length > 0` is factored past the unfactored `xs[0] > 0`, it short-circuits on `[]` and hides the out-of-bounds `xs[0]`.

3. **Result enumeration and `_ensures` guarding are inconsistent.**
   - `extractResultDomain` scans each `//@ ensures` clause independently, allowing a partial domain in a later clause (e.g. `//@ ensures xs.length > 0` followed by `//@ ensures \result === xs[0]`) to be hoisted past an earlier guard.
   - `guardCandidates = resDom !== null || wantsCandidates` leaves `_ensures` unguarded for non-`_valid` functions — breaking hand-written `U.filter(r => fn_ensures(..., r))` callers and making `--candidates=fn` silently alter `fn_ensures`.
   - `candidateGuard` only checks explicit `callee_requires`, missing implicit `nat` (`>= 0`) parameter bounds on callees.

4. **Guarded disjunctions and upper-only `nat` bounds are overly restrictive.**
   - Guarded domains like `(xs.length === 0 && \result === 0) || (xs.length > 0 && \result === firstOf(xs))` or `(xs.length > 0 && i === xs[0]) || i === 5` fail closed even though every branch has a safe guarded finite domain.
   - Upper-only `nat` bounds (`forall(i: nat, i < xs.length ==> ...)` or `//@ type \result nat` with `//@ ensures \result <= n`) fail to enumerate even though `0` is intrinsic to `nat`.

5. **Cross-backend Quint divergences on `/` `%` and `range`.**
   - LemmaScript uses JS truncating signed `%` and `bigint /` (`JSRem` / `JSTruncDiv` in Dafny, `Int.tmod` / `Int.tdiv` in Lean). In Quint `0.32.0`, native `-5 / 2 == -2` and `-5 % 2 == -1` pass in the TypeScript and Rust simulators but **fail in TLC and Apalache** (which inherit TLA+'s floored/Euclidean semantics).
   - `tryEmitRepeatList` emits `range(0, n).foldl(...)`. `range(i, j)` for `i > j` is UB in Quint and actively counts backwards in the TypeScript simulator (`Immutable.Range(0, -1)` yields `[0]`).

---

## Two small algebras, one lowering pass

We replace the separate `emitExpr` / `candidateGuard` / `extract*Domain` traversals with two small, composable algebras built over `quint-ir.ts`:

| Layer | Responsibility | Output |
|---|---|---|
| **Definedness** | Single-pass expression lowering with ordered McCarthy well-formedness guards and cross-backend truncating arithmetic. | `LoweredExpr` |
| **Enumeration** | Finite-domain extraction obeying distinct obligations for result oracles vs. quantifiers, reusing already-lowered `LoweredExpr`s. | `DomainPlan` |

---

### 1. Definedness algebra (`LoweredExpr`)

Lowering takes an expression `e` and an immutable tracking context `{ untrusted: ReadonlySet<string>, controlDep: boolean }` and returns a single `LoweredExpr`:

```ts
export interface LoweredExpr {
  readonly expr: QExpr;      // lowered Quint IR expression
  readonly wf: QExpr | null; // ordered definedness predicate for untrusted/control-dep partial ops
  readonly isTotal: boolean; // true iff `e` contains NO partial ops anywhere (even input-only)
  readonly untrusted: boolean; // true iff `e` depends on any binder in `ctx.untrusted`
}
```

**Compositional rules (left-to-right short-circuit logic):**

- **Atoms (`var`, `num`, `bigint`, `bool`, `str`):** `wf = null`, `isTotal = true`, `untrusted = (kind === "var" && ctx.untrusted.has(name))`.
- **Eager operators** (`+`, `-`, `*`, `===`, `!==`, `<`, `<=`, `>`, `>=`, **`<==>` (`iff`)**, `!`, unary `-`, record/array literals, `in`, `set.has`, `map.has`, `map.keys`, `array.includes`, record/union field projections):
  Lower all subexpressions under `ctx`; `wf = and(wf_1, ..., wf_k)`; `isTotal = all total`; `untrusted = any untrusted`. Keeping `iff` eager matches both Quint evaluators.
- **Short-circuit binary operators (`&&`, `||`, `==>`):**
  Lower `left` under `ctx`; lower `right` under `rCtx = { ...ctx, controlDep: ctx.controlDep || left.untrusted }`.
  `wf = and(left.wf, right.wf ? (op === "||" ? (left.expr or right.wf) : (left.expr implies right.wf)) : null)`.
- **Conditional (`c ? t : e`):**
  Lower `c` under `ctx`; lower `t`, `e` under `bCtx = { ...ctx, controlDep: ctx.controlDep || c.untrusted }`.
  `wf = and(c.wf, (t.wf || e.wf) ? if (c.expr) (t.wf ?? true) else (e.wf ?? true) : null)`.
- **Partial operations** (all set `isTotal = false`; contribute their precondition to `wf` iff `ctx.controlDep` or an operand is `untrusted`):
  - `arr[i]` → `(0 <= i) and (i < arr.length())`
  - `m.get(k)` → `(k).in(m.keys())`
  - `a / b`, `a % b` → `b != 0`
  - `callee(a_1, ..., a_k)` →
    1. Implicit `nat` parameter checks (`0 <= a_j` for each parameter `p_j: nat`, and recursively for `nat` fields in structured parameters where needed), **before**
    2. `callee_requires(model_..., a_1, ..., a_k)` when `callee` has `requires`.

**Always guard `_ensures`:**
Every `fn_ensures` lowers each clause under `{ untrusted: new Set(["\\result"]), controlDep: false }` and emits `wf ? (wf and clause) : clause` — **unconditionally**, regardless of whether `fn_valid` or `--candidates=fn` is requested. Unconditional input-only subexpressions (like `firstIsPos`'s `readAt(xs, 0)`) remain untouched (`wf = null`); candidate-dependent and control-dependent partial ops are always guarded, making `fn_ensures` total on speculative candidates and invariant to `--candidates`.

**Truncating signed `/` and `%`:**
Real division (`ty.kind === "real"`) remains rejected. Integer `/` and `%` lower to pure module-local helpers mirroring LemmaScript's `JSTruncDiv` and `JSRem` (emitted on demand with collision-free names only when `/` or `%` appears in the module):

```quint
pure def __lsq_truncDiv(a: int, b: int): int = {
  val q = (if (a < 0) (-a) else a) / (if (b < 0) (-b) else b)
  if ((a < 0) != (b < 0)) (-q) else q
}

pure def __lsq_truncMod(a: int, b: int): int = {
  val r = (if (a < 0) (-a) else a) % (if (b < 0) (-b) else b)
  if (a < 0) (-r) else r
}
```

Because both operands passed to Quint's native `/` and `%` are non-negative (with positive divisor under `b != 0`), TypeScript, Rust, TLC, and Apalache all agree on every signed input (`-5 / 2 == -2`, `-5 % 2 == -1`, `5 / -2 == -2`, `5 % -2 == 1`, `-5 / -2 == 2`, `-5 % -2 == -1`).

**Safe structural folds:**
`tryEmitRepeatList` emits `(if (n <= 0) [] else range(0, n).foldl([], ...))`, eliminating the `range(0, n)` UB when `n < 0`.

---

### 2. Enumeration algebra (`DomainPlan`)

Finite-domain extraction produces a `DomainPlan` whose `prefix` and `domain` are **already-lowered `LoweredExpr`s** — eliminating `domainSources: TExpr[]` and ensuring every subexpression is lowered once:

```ts
export interface DomainPlan {
  /** Already-lowered v-free guards factored ahead of domain construction (in order). */
  readonly prefix: readonly LoweredExpr[];
  /** Already-lowered finite Set[T] domain for v, safe to evaluate under `prefix`. */
  readonly domain: LoweredExpr;
  /** Remaining unabsorbed conjuncts in original relative order, to be lowered in v's scope. */
  readonly residual: readonly TExpr[];
}
```

#### Prefix factoring law (shared by both obligations)

Given conjuncts `c_0, ..., c_{m-1}` for bound variable `v`:

- While no conjunct has been left unfactored (`unfactored` is empty), any leading `v`-free conjunct `c_k` (even non-total, such as `m.has(k)` followed by `m.get(k) > 0`) moves directly into `prefix` in its original order — it crosses nothing.
- Once `unfactored` is non-empty, a later `v`-free conjunct `c_k` may move to `prefix` **only if**:
  1. `c_k` is syntactically total (`isTotalExpr(c_k)`), **and**
  2. **every** conjunct currently in `unfactored` — both `v`-dependent conjuncts and previously unfactored `v`-free conjuncts — is syntactically total.

As soon as any non-total conjunct enters `unfactored`, prefix factoring stops. This rejects Counterexample #2 (`i !== skip && xs[0] > 0 && xs.length > 0 && ...`) while still factoring `xs.length > 0` past total `0 <= i` or `i !== skip`.

#### Two distinct correctness obligations

After prefix factoring yields `prefix` and remaining conjuncts `r_0, ..., r_{p-1}`, scanning `r` left-to-right stops as soon as a point equality (`v === E`), collection membership (`v in C`), or complete `[lo, hi]` interval is found. Let `D_idx` be the chosen domain conjunct indices, `maxIdx = max(D_idx)`, and `crossed = { r_j | j < maxIdx, j ∉ D_idx }`.

| | Obligation 1: Result enumeration (`_valid`) | Obligation 2: Quantifier enumeration (`forall` / `exists`) |
|---|---|---|
| **Goal** | `domain` covers every admissible result of `fn_ensures(x, r)`. | Restricting to `domain` preserves both truth value **and definedness** over all `v : T`. |
| **Domain safety (non-total `E` in `domain`)** | Allowed only if `crossed` is empty, or `crossed` is a single provably-satisfiable total one-sided integer bound (`lo <= v` / `lo < v` for `int`/`nat`; `v <= hi` / `v < hi` for `int`). | Same as `_valid`. |
| **Excluded-value definedness (`crossed`)** | Not required for total `domain`: `_valid` filters every candidate through the complete, ordered, guarded `fn_ensures`, and excluded values cannot satisfy the total bound anyway. | **Every conjunct in `crossed` MUST be syntactically total.** If any partial op precedes a chosen domain bound (`xs[i] > 0 && 0 <= i && i < xs.length`, or `0 <= i && xs[i] > 0 && i < xs.length`), reject extraction and fail closed. |
| **On failure** | Omit `<fn>_valid` (keep `<fn>_ensures`). | Emit a strict error diagnostic (fail closed). |

**Why the two obligations diverge on Counterexample #1:**
- In `//@ ensures xs[\result] > 0` / `//@ ensures 0 <= \result && \result < xs.length`, excluding `r ∉ xs.indices()` from `_valid` is sound: no `r` outside `[0, xs.length)` can satisfy the second clause, and `fn_valid` filters every candidate in `xs.indices()` through the complete ordered `fn_ensures`. On `[]`, `fn_valid([]) == Set()` (admitting nothing).
- In `forall(i, xs[i] > 0 && 0 <= i && i < xs.length ==> xs[i] < 10)`, excluding `i ∉ xs.indices()` turns `xs[i] > 0` into vacuous `true` on `[]`, hiding an out-of-bounds read on every integer `i`. Obligation 2 therefore forbids crossing any non-total conjunct before a domain bound.

#### Guarded domains and disjunctions

- **Guarded conjunctions:**
  - In **quantifiers**, `prefix` wraps the quantifier directly: `prefix ==> domain.forall(...)` or `prefix && domain.exists(...)`, with `wf` guarded by `prefix`.
  - In **`_valid`**, treating `//@ ensures` clauses `[E_0, ..., E_{m-1}]` as an ordered conjunction yields a `DomainPlan`; when `prefix` is non-empty, `_valid` emits `(if (prefix) domain else Set()).filter(...)` so a partial domain in a later clause (e.g. `//@ ensures xs.length > 0` followed by `//@ ensures \result === xs[0]`) is never evaluated when the earlier guard fails.
- **Disjunctions (`B_1 || ... || B_k`):**
  Every branch `B_j` is planned independently under the applicable obligation (Obligation 1 for `_valid`, Obligation 2 for quantifiers). Extraction succeeds iff **every** branch yields a safe finite domain:
  - A branch with `domain_j.isTotal` is safe unconditionally (emitting `if (prefix_j) domain_j else Set()` if `prefix_j` is non-empty, or `domain_j` otherwise).
  - A branch with non-total `domain_j` is safe in a disjunction iff `prefix_j` is **non-empty**, emitting `if (prefix_j) domain_j else Set()` (whose lowered `wf` is `prefix_j.wf and (prefix_j implies domain_j.wf)`).
  - If any branch lacks a finite domain, has an unguarded non-total domain in a disjunction (e.g. `(xs.length === 0 && \result === 0) || \result === firstOf(xs)`), or violates Obligation 2 in a quantifier, fail closed.
  - When all branches have empty `residual`, the union `D_1.union(...).union(D_k)` is exact; if any branch has a non-empty `residual`, the original disjunction is preserved as the residual predicate.

#### Intrinsic `nat` bounds

For any binder or result with `ty.kind === "nat"`:
- `0` is intrinsic to `nat`. If an upper bound (`v < hi`, `v <= hi`, `v + k <= hi`) is discovered without an explicit lower bound, default `lo = 0` (`v < xs.length` lowers directly to `xs.indices()`, `v <= n` to `0.to(n)`).
- When a discovered domain can contain negative integers (explicit lower bound like `-1 <= v`, point equality `v === x`, collection membership `v in s`, or union of branches), filter out negative values (`_nat >= 0` on quantifiers; `(0 <= _r) and fn_ensures(...)` on `_valid`).

---

## Verification properties

Implementation must be validated with Quint-executed regression tests covering:
1. **Obligation 2 counterexamples:** `xs[i] > 0 && 0 <= i && i < xs.length`, `0 <= i && xs[i] > 0 && i < xs.length`, and prefix factoring blocked by an unfactored partial conjunct (`i !== skip && xs[0] > 0 && xs.length > 0 && i === firstOf(xs)`) all fail closed.
2. **Obligation 1 vs. 2 contrast:** multi-clause guarded `_valid` (`//@ ensures xs.length > 0` / `//@ ensures \result === xs[0]`) and guarded disjunctions (`guardedChoice_valid`, `(xs.length > 0 && i === xs[0]) || i === 5`) emit and evaluate cleanly on empty and non-empty inputs; unguarded partial disjunction branches fail closed.
3. **Always-guarded `_ensures` + `nat` callee guards + safe `repeatVal`:** non-`_valid` record/list `_ensures` reject out-of-bounds candidates without crashing; `_ensures` is identical with or without `--candidates`; `nat` parameter checks fire before `callee_requires`; `repeatVal(-1, v) == []`.
4. **Upper-only `nat` bounds:** `forall(i: nat, i < xs.length ==> ...)`, `exists(i: nat, i <= n && ...)`, and `//@ type \result nat` with `//@ ensures \result <= n` enumerate cleanly without negative values.
5. **Cross-backend truncating `/` and `%`:** all four sign combinations (`±5 / ±2`, `±5 % ±2`, plus `0`) match JS/LemmaScript semantics in Quint TS, Rust, TLC, and Apalache.
6. **Existing suite + case studies:** all existing unit/differential/hygiene/mutation tests and Folio, Quintet, Baton, and Runoff pass cleanly.
