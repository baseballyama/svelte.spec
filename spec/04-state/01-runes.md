---
id: sec-runes
title: Runes
---

A **rune** is a compile-time construct written as an ECMAScript `CallExpression` whose callee names one of the rune names below. Runes have no grammar of their own: they are matched by the ECMAScript productions of `@Program` and `@Expression`, and every restriction on them is a static semantic rule of this clause or of the clause that defines the rune.

## Rune names {#sec-rune-names}

The **rune names** are:

| Rune name | Defined by |
|---|---|
| `$state`, `$state.raw` | [[ref:sec-state-declarations]] |
| `$state.snapshot` | [[ref:sec-state-snapshot]] |
| `$state.eager` | [[ref:sec-state-eager]] |
| `$derived`, `$derived.by` | [[ref:sec-derived]] |
| `$effect`, `$effect.pre`, `$effect.root`, `$effect.tracking`, `$effect.pending` | [[ref:sec-effects]] |
| `$props`, `$props.id`, `$bindable`, `$host` | [[ref:sec-props-rune]] |
| `$inspect`, `$inspect().with`, `$inspect.trace` | [[ref:sec-inspect-rune]] |

The **base rune names** are the rune names that are identifiers: `$state`, `$derived`, `$effect`, `$props`, `$bindable`, `$inspect` and `$host`.

The **state creation runes** are `$state`, `$state.raw`, `$derived` and `$derived.by`.

## Static semantics: rune references {#sec-rune-references}

In a component in runes mode and in a Svelte module, an `IdentifierReference` whose name is a base rune name and that does not resolve to a binding of the enclosing scopes ([[ref:sec-scoping]]) is a **rune reference**. A synthetic store subscription binding ([[ref:sec-store-subscriptions]]) counts as a binding: if a component declares a store named `state` in its instance script, `$state` refers to the subscription, not to the rune (the compiler then emits the warning `store_rune_conflict` for each call of it, see [[ref:sec-store-subscriptions]]).

- [[req:state.rune.shadowed]] An identifier whose name is a base rune name and that resolves to a binding (for example a function parameter named `$state`) MUST NOT be treated as a rune reference; it evaluates as an ordinary ECMAScript identifier reference.

The **rune keypath** of a rune reference is the rune reference's name followed by `.name` for each non-computed `MemberExpression` whose object is the previous part of the chain, as computed by the following operation.

### GetRuneName ( call, scope ) {#sec-getrunename}

```algorithm
GetRuneName(call, scope)
1. If call is not a CallExpression, return null.
2. Let n be call.callee and let keypath be the empty String.
3. Repeat, while n is a MemberExpression,
   a. If n is computed or n.property is not an Identifier, return null.
   b. Set keypath to the string-concatenation of ".", n.property.name and keypath.
   c. Set n to n.object.
4. If n is a CallExpression whose callee is an Identifier, then
   a. Set keypath to the string-concatenation of "()" and keypath.
   b. Set n to n.callee.
5. If n is not an Identifier, return null.
6. If n.name resolves to a binding in scope, return null.
7. Let name be the string-concatenation of n.name and keypath.
8. If name is a rune name, return name.
9. Return null.
```

A CallExpression `call` is a **rune call** of rune `r` if `GetRuneName(call, scope)` is `r`, where `scope` is the scope of `call`. `GetRuneName` ignores whether a call or a member access is optional, so `$state?.(0)`, `$state?.raw(0)` and `$state.snapshot?.(x)` are rune calls. The parent of an optional rune call is the `ChainExpression` that wraps it; the placement rules of the rune are applied to that parent, so an optional call of a rune that has placement rules (for example `let x = $state?.(0)`) is rejected by them ([[ref:state.placement.optional-call]]).

- [[req:state.rune.optional-call]] An optional rune call of a rune that may appear in any expression position MUST behave as the corresponding non-optional rune call: `$state.snapshot?.(x)` returns `$state.snapshot(x)`.

> NOTE: TypeScript type annotations and assertions (`$state<number>(0)`, `$state(0) as number`, `$state(0)!`, `$state(0) satisfies number`) are removed before analysis and do not change whether a call is a rune call or where it is placed.

## Static semantics: early errors {#sec-runes-early-errors}

The following rules apply to every rune reference in a component in runes mode or in a Svelte module. Let `current` be the rune reference and `name` its name.

- While the parent of `current` is a `MemberExpression` whose object is `current`:
  - [[req:state.rune.computed-property]] It is a compile error with code `rune_invalid_computed_property` if the member expression is computed (for example `$state['raw'](0)`).
  - Otherwise `name` becomes `name` + `.` + the property name (for a private name, with its `#`: `$state.#raw` is not `$state.raw`) and `current` becomes the member expression. If `name` is not a rune name, then:
    - [[req:state.rune.renamed-state-frozen]] if `name` is `$state.frozen`, it is a compile error with code `rune_renamed`;
    - [[req:state.rune.renamed-effect-active]] if `name` is `$effect.active`, it is a compile error with code `rune_renamed`;
    - [[req:state.rune.removed-state-is]] if `name` is `$state.is`, it is a compile error with code `rune_removed`;
    - [[req:state.rune.invalid-name]] otherwise it is a compile error with code `rune_invalid_name` (for example `$state.foo`, `$props.foo`, `$state.raw.foo`, `$state.#raw`).

> NOTE: The reference implementation drops the `#` when it checks the name, so it accepts `$state.#raw(0)` in a class with a private name `#raw`, and leaves the expression in its output. This is a defect (Annex F).

- [[req:state.rune.missing-parentheses]] It is a compile error with code `rune_missing_parentheses` if `current` is not the callee of a `CallExpression`: for example `let x = $state;`, `typeof $state`, `new $state(0)` and `` $state`text` ``.
- [[req:state.rune.missing-parentheses-argument]] In particular, it is a compile error with code `rune_missing_parentheses` if `current` is an argument of a `CallExpression` (for example `console.log($state)`).

> NOTE: The reference implementation accepts a rune reference used as an argument of a call (`console.log($state)`, `fn($state.raw)`), because it only checks that the parent node is a `CallExpression` (`Identifier.js` in phase 2-analyze, a condition already present before sveltejs/svelte#12651), not that the reference is its callee. The compiled code then reads a global variable of that name; in development mode on the client this throws `rune_outside_svelte`, otherwise a `ReferenceError`. This is a bug of the reference implementation: its documentation states that runes are not values and that "you can't assign them to a variable or pass them as arguments to a function" (`02-runes/01-what-are-runes.md`), and the documentation of `rune_missing_parentheses` (sveltejs/svelte#18589) that they "can't be assigned to a variable or passed to a function, only called. Referencing one without parentheses is therefore an error". The test `04-state/rune-as-call-argument` is an expected failure of the reference implementation.

The following rules apply to every rune call `call` of rune `r`:

- [[req:state.rune.spread]] It is a compile error with code `rune_invalid_spread` if `r` is not `$inspect` and an argument of `call` is a `SpreadElement`.
- [[req:state.rune.no-arguments]] It is a compile error with code `rune_invalid_arguments` if `r` is one of `$props`, `$props.id`, `$host` or `$effect.tracking` and `call` has one or more arguments.
- It is a compile error with code `rune_invalid_arguments_length` if the number of arguments of `call` is not allowed for `r` by the following table:

  | Rune | Allowed number of arguments |
  |---|---|
  | `$state`, `$state.raw`, `$bindable`, `$inspect.trace` | zero or one |
  | `$derived`, `$derived.by`, `$effect`, `$effect.pre`, `$effect.root`, `$inspect().with`, `$state.snapshot`, `$state.eager` | exactly one |
  | `$inspect` | one or more |

  - [[req:state.rune.arguments-state]] For `$state` and `$state.raw`, two or more arguments are rejected with `rune_invalid_arguments_length`.
  - [[req:state.rune.arguments-snapshot]] For `$state.snapshot`, zero or two or more arguments are rejected with `rune_invalid_arguments_length`.
  - [[req:state.rune.arguments-eager]] For `$state.eager`, zero or two or more arguments are rejected with `rune_invalid_arguments_length`.

The placement rules of each rune are given in the clause that defines it ([[ref:sec-state-placement]] for the state creation runes).

> NOTE: When a source text violates several of the rules of this clause, which of the applicable codes is reported is implementation-defined ([[ref:sec-annex-e-04-state]]).

## Static semantics: runes in legacy mode {#sec-runes-legacy-mode}

In a component in legacy mode, an identifier whose name starts with `$` and that is not declared refers to a store subscription ([[ref:sec-annex-b-legacy]]); this includes the base rune names. Rune calls therefore do not occur in legacy mode, and the rules of [[ref:sec-runes-early-errors]] do not apply.

- [[req:state.rune.legacy-store-subscription]] In a component compiled with `runes: false` (compile option or `<svelte:options runes={false} />`), `$state(0)` and `$state.raw(0)` MUST be accepted; they denote a call of the value of the store subscription `$state`.

The compiler nevertheless rejects the declaration forms of three runes in a legacy-mode component where no store subscription can exist:

- [[req:state.rune.invalid-usage]] In a component in legacy mode, it is a compile error with code `rune_invalid_usage` if a `VariableDeclarator` has an init that is a `CallExpression` whose callee is the `Identifier` `$state`, `$derived` or `$props`, and that identifier resolves neither to a binding ([[ref:state.rune.shadowed]]) nor to a store subscription binding ([[ref:sec-store-subscriptions]]). Because store subscriptions are only created in the instance script, this applies to such declarations in the module script (`<script module>`), for example `let count = $state(0);` there.
- [[req:state.rune.invalid-usage-instance]] The same declaration in the instance script of a component in legacy mode (`let count = $state(0);`) declares a variable initialized with a call of the store subscription `$state` and MUST NOT cause `rune_invalid_usage`.

> NOTE: The reference implementation also rejects a declaration whose callee resolves to a parameter named `$state`, `$derived` or `$props` (`function f($state) { let x = $state(0); }`), because it tests only whether the binding is a store subscription. This is a defect (Annex F).

> NOTE: The rule looks only at a callee that is an identifier. In the module script of a legacy-mode component, `let x = $state.raw(0);` and other references to `$`-prefixed names are rejected with `store_invalid_subscription` instead ([[ref:sec-store-subscriptions]]).

## Runtime semantics: runes outside Svelte code {#sec-runes-outside-svelte}

Code that is not compiled by Svelte (a plain `.js` module, for example) cannot use runes. In development mode, the client runtime of the reference implementation defines accessor properties on the global object for some base rune names so that such use is reported with a code.

- [[req:state.rune.outside-svelte]] In development mode on the client, once the `svelte` module has been loaded, reading the global variable `$state`, `$derived`, `$effect`, `$inspect`, `$props` or `$bindable` from code that is not compiled by Svelte MUST throw a runtime error with code `rune_outside_svelte`, unless a value other than `undefined` has been assigned to that global variable. An assignment of `undefined` restores this behavior.

> NOTE: In production mode and on the server, the read is an ordinary reference to an undeclared global and throws a `ReferenceError`.
