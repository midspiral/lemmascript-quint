# Hygienic Binding in Quint Contract Emission

Design for separating lexical binding from Quint surface rendering in `lemmascript-quint`.

## The problem

`src/emit.ts` historically lowered LemmaScript Typed IR directly into Quint strings. That mixed four distinct concerns inside string interpolation:

1. **Binding** — which occurrence refers to which parameter, quantifier variable, local `val`, or module-level definition.
2. **Definedness** — guarding partial operations in evaluation order during candidate enumeration.
3. **Enumeration** — extracting a finite Quint `Set` domain plus residual predicate from a guard.
4. **Interpretation dependencies** — threading `model_<fn>` parameters through callers of abstract or unlowered pure functions.

Because printable names were chosen eagerly on strings rather than from lexical structure, capture bugs kept recurring in new shapes:

```ts
export function _item(): number {
  //@ ensures \result === 2
  return 2;
}

export function same(item: number): boolean {
  //@ ensures \result === (item === _item())
  return item === _item();
}
```

`safeParamName("item")` mapped parameter `item` to `_item`, colliding with the zero-argument helper `_item`. The emitter produced:

```quint
pure def same(_item: int): bool =
  (_item == _item)
```

Quint typechecked it silently and `same_valid(3)` returned `Set(true)`.

Related failures share the same root cause:
- Synthetic binders (`_idx` in `xs.includes(...)`, `_acc`/`_el`/`_h`/`_i` in structural folds) colliding with source parameters or nested generated expressions.
- Sanitized reserved-word binders (`item` → `_item`) colliding with source parameters named `_item` or with zero-argument helpers (`_item0`).
- Wildcard source binders (`_`) emitted verbatim into Quint expressions where `_` cannot be referenced.
- String-based head substitution (`_el`) drifting out of sync with the lambda parameter (`_h`).

Patching individual collision sites with ad-hoc `used` sets treats symptoms. Every new lowering or fresh-name fallback can reintroduce capture.

## Separation of concerns

This redesign decomposes the emitter along three independent boundaries and delivers **binding first**, leaving definedness and enumeration structure unchanged until binding is settled:

| Concern | Principle |
|---|---|
| **Binding** *(this milestone)* | Expressions refer to unique binder identities; printable names are assigned only during rendering. |
| **Definedness** *(next)* | Lowering pairs an expression with its ordered definedness conditions. |
| **Enumeration** *(next)* | Domain extraction yields a finite domain plus residual predicate with explicit safety conditions. |

## Hygienic Quint IR (`src/quint-ir.ts`)

Instead of returning raw Quint strings, expression lowering produces a small typed Quint AST (`QExpr`) with explicit binding structure:

- **Unique binder identities (`Binder`).** Every local binding—function parameters, `model_<fn>` parameters, `\result`, `_valid` filter variables, quantifier binders, lambda parameters, and `val` bindings in blocks—is allocated a fresh `Binder` with a numeric `id` and a readable `hint`. Two distinct bindings never share an `id`, regardless of their source names.
- **Local vs. global separation.** Local references are `{ kind: "var", binder }` (resolved strictly by `binder.id`); calls to function-typed parameters are `{ kind: "call", callee: { kind: "binder", binder }, args }`. Module-level definitions, zero-argument helpers, union constructors, and built-in operators (`Set`, `range`, `q::debug`) are `{ kind: "global", name }` or `{ kind: "call", callee: { kind: "global", name }, args }`. A local binder and a module-level symbol can never be confused.
- **Lexical environments (`ScopeEnv`).** Lowering carries a `Map<string, Binder>` from source names to active `Binder`s. Entering a quantifier, fold lambda, or local `let` creates an extended map; inner bindings shadow outer source names in the map without mutating the outer scope.
- **Single hygienic renderer (`renderDef` / `renderExpr`).** Rendering a definition runs in two steps:
  1. Collect all `freeGlobals` (every global symbol name referenced anywhere in the definition body or clauses).
  2. Walk the AST with an active scope (`inScope: Set<string>`) and assignment table (`Map<number, string>`). Each `Binder` receives a valid Quint identifier derived from its `hint` that is disjoint from `QUINT_RESERVED` (including `_`), `freeGlobals`, any caller-supplied module reservations, and all lexically enclosing names in `inScope`. Sibling scopes release their names on exit so readable names (`i`, `s`, `_acc`) are reused naturally.
- **Immutability by construction.** Every `QExpr` and `Binder` constructor snapshots its collection arguments (`parts`, `args`, `params`, `elems`, `fields`, `lets`, `avoid`) into fresh readonly structures. Reusing or extending a caller-owned array (such as a growing prefix of guard conjuncts) can never retroactively mutate a previously constructed IR node.
- **Fail-closed invariant.** Rendering a `QVar` whose `Binder.id` is not bound in an enclosing `QDef`, `QLambda`, or `QBlock` throws immediately. Dangling or mismatched synthetic binders (such as `_el` vs. `_h`) become impossible to emit silently.

## Verification property: alpha-renaming invariance

Binding correctness gives a clean behavioral test: **alpha-renaming invariance**.

For any supported LemmaScript function (scalar contracts, `includes`/`in`, quantifiers, nested quantifiers, `model_<fn>` calls, structural folds, and record candidates), consistently renaming any source parameter, local `const`, or quantifier binder to any adversarial name—Quint keywords (`item`, `all`, `val`, `in`), underscore-prefixed collisions (`_item`, `_item0`, `_idx`, `_el`, `_h`, `_acc`, `_i`, `_s`, `_r`, `_res`, `_exact`, `_b`, `_v`), zero-argument helper names, or `_`—must produce Quint code that typechecks and evaluates identically to the original.

Existing case studies (Folio, Quintet, Baton, and Runoff) additionally serve as a regression suite: with no collisions present, generated contracts remain byte-for-byte unchanged.
