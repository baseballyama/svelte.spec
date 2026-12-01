---
id: sec-async-enabling
title: Enabling asynchronous reactivity
---

## Syntax {#sec-async-enabling-syntax}

This chapter introduces no new productions. An `AwaitExpression` is already accepted wherever the grammar uses the external nonterminal `@Expression`, which is parsed with the `[+Await]` parameter, and the instance script is parsed as a module, where `await` is permitted at the top level (see [[ref:sec-external-expression]]). Whether such an `await` is allowed is decided by the static semantics below, not by the grammar.

## Static semantics {#sec-async-enabling-static-semantics}

### IsSuspendingAwait ( node ) {#sec-issuspendingawait}

The abstract operation IsSuspendingAwait takes a node `node` that is an `AwaitExpression` of a component or of a `.svelte.js`/`.svelte.ts` module, and returns a Boolean.

```algorithm
IsSuspendingAwait(node)
1. If node is in the instance script of a component and is not contained in any function
   (function declaration, function expression, arrow function, method, getter, setter or
   class static block), return true. This includes an await nested in statements such as
   `if` blocks or plain blocks, and an await inside a `$state(...)` or `$props()` default.
2. Let root be the nearest enclosing node, searching outwards from node, that is either
   a. a template expression: the expression of an expression tag, of an attribute value
      or attribute shorthand, of a spread attribute, of a directive, of an attachment, of a
      block opening or continuation tag, of a `{@html}`, `{@render}` or `{@const}` tag, or of the `this` attribute of a special element; or
   b. the argument of a `$derived(...)` call, in a component or a module;
   and stop the search at the first enclosing function.
3. If root exists (that is, it was reached before any enclosing function), return true.
4. Return false.
```

An `AwaitExpression` for which IsSuspendingAwait returns true is a *suspending await expression*. A `for await` statement whose position satisfies step 1 suspends the instance script in the same way and is treated as a suspending await expression.

> NOTE: An `await` in the module script (`<script module>`) or at the top level of a `.svelte.js` module is an ordinary ECMAScript top-level await of that JavaScript module: it is not a suspending await expression and needs no option. An `await` inside an async function, including an async arrow function passed to `$derived.by`, used as an event handler or called from the template, is an ordinary `await`.

### Positions of suspending await expressions {#sec-async-suspending-positions}

In async mode a suspending await expression MAY appear:

- at the top level of the instance script ([[ref:sec-async-script]]);
- in the argument of `$derived(...)` ([[ref:sec-async-derived]]);
- in any template expression ([[ref:sec-async-expressions]]), except those listed in [[ref:sec-async-enabling-early-errors]].

- [[req:async.suspending.positions]] In async mode, a suspending await expression MUST be accepted, and evaluated as specified in this chapter, in: expression tags; attribute values, spread attributes, `class:` and `style:` directives; props of components; the `this` attribute of `svelte:element`; the expressions of `{#if}`, `{:else if}`, `{#each}` and `{#key}` blocks; `{@html}` tags; arguments of `{@render}` tags; and the initializers of `{@const}` tags.

> NOTE: The reference implementation also accepts a suspending await expression in the key expression of an `{#each}` block, but generates invalid client code for it. This specification does not define the behavior of such a key.

## Static semantics: early errors {#sec-async-enabling-early-errors}

The following rules apply to every suspending await expression of a component (and, for the `$derived` rule, of a module). They are checked in this order, so a component that violates several reports the first.

- [[req:async.enable.required-tla]] It is a compile error with code `experimental_async` if the instance script contains a suspending await expression that is not inside a `$derived(...)` argument (a top-level `await` or `for await`) and the `experimental.async` option is not `true`.
- [[req:async.enable.required-derived]] It is a compile error with code `experimental_async` if the argument of a `$derived(...)` call, in a component or in a `.svelte.js`/`.svelte.ts` module, contains a suspending await expression and the `experimental.async` option is not `true`.
- [[req:async.enable.required-template]] It is a compile error with code `experimental_async` if a template expression contains a suspending await expression and the `experimental.async` option is not `true`.
- [[req:async.enable.order]] When the `experimental.async` option is not `true`, the `experimental_async` error MUST be reported for a suspending await expression even if the component is in legacy mode.
- [[req:async.enable.runes-only]] It is a compile error with code `legacy_await_invalid` if a component that is not in runes mode (see [[ref:sec-mode-determination]]) contains a suspending await expression, even when the `experimental.async` option is `true`.
- [[req:async.enable.illegal-directive]] It is a compile error with code `illegal_await_expression` if a suspending await expression appears in the expression of a `use:`, `transition:`, `in:`, `out:` or `animate:` directive, in an attachment (`{@attach ...}`), or in the getter or setter of a function binding (`bind:x={get, set}`). (A plain binding expression that is an `await` expression is not a valid binding target and is rejected with `bind_invalid_expression` instead.) For a function binding, an `await` directly in the body of the getter or of the setter counts, even when that function is async. An `await` inside a function nested in the expression (for example, an async action parameter or an async attachment function) does not.

- [[req:async.enable.non-suspending]] An `await` that is not a suspending await expression MUST NOT cause any of the errors above: such awaits are permitted in async functions of the instance script, in async functions in the template, in `$derived.by` callbacks and in the module script, whatever the value of `experimental.async`.

> NOTE: The reference implementation does not treat a top-level `for await` statement as suspending: it accepts it without the option and generates invalid JavaScript. This specification requires the `experimental_async` error (and, in async mode, suspension of the script), as for any other top-level `await`.

## Runtime semantics: the runtime async mode {#sec-async-runtime-mode}

Code compiled in async mode marks the runtime as being in async mode when it is loaded. Once marked, the runtime stays in async mode for the rest of the program. The client behaviors specified in this chapter, and the differences of async mode listed in [[ref:sec-async-order]], apply when the runtime is in async mode.

If the runtime is not in async mode, `fork(fn)` and `hydratable(...)` MUST throw a runtime error with code `experimental_async_required`.

> NOTE: Since the mode is a property of the whole runtime instance, a program that mixes components compiled with and without `experimental.async` runs all of them in async mode once any async component has been loaded. The conformance suite cannot test `experimental_async_required`, because its tests share a runtime instance per process.
