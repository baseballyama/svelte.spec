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
   class static block), and is not contained in the destructuring pattern of a `$props()`
   declaration or in an argument of a `$inspect(...)` call, return true. This includes an
   await nested in statements such as `if` blocks or plain blocks, and an await in the
   argument of `$state(...)`.
2. Let root be the nearest enclosing node, searching outwards from node, that is either
   a. a template expression: the expression of an expression tag, of an attribute value
      or attribute shorthand, of a spread attribute, of a directive, of an attachment, of a
      block opening or continuation tag, of a `{@html}`, `{@render}` or `{@const}` tag, or of the `this` attribute of a special element; or
   b. the argument of a `$derived(...)` call, in a component or a module;
   and stop the search at the first enclosing function.
3. If root exists (that is, it was reached before any enclosing function), return true.
4. Return false.
```

An `AwaitExpression` for which IsSuspendingAwait returns true is a *suspending await expression*. A `for await` statement whose position satisfies step 1 is treated as a suspending await expression by the early errors of this clause. The behavior of a component that contains such a statement and is compiled in async mode is not defined by this specification.

> NOTE: The reference implementation analyzes the destructuring pattern of a `$props()` declaration (for example a default value, `let { x = await p } = $props()`) and the arguments of `$inspect(...)` as if they were inside a function. It therefore accepts an `await` there with or without the `experimental.async` option, and in both cases generates client code that is not valid JavaScript (the `await` ends up in a function that is not async). Such an `await` is not a suspending await expression, and this specification does not define the behavior of a component that contains one.

> NOTE: An `await` in the module script (`<script module>`) or at the top level of a `.svelte.js` module is an ordinary ECMAScript top-level await of that JavaScript module: it is not a suspending await expression and needs no option. An `await` inside an async function, including an async arrow function passed to `$derived.by`, used as an event handler or called from the template, is an ordinary `await`.

### Positions of suspending await expressions {#sec-async-suspending-positions}

In async mode a suspending await expression MAY appear:

- at the top level of the instance script ([[ref:sec-async-script]]);
- in the argument of `$derived(...)` ([[ref:sec-async-derived]]);
- in any template expression ([[ref:sec-async-expressions]]), except those listed in [[ref:sec-async-enabling-early-errors]].

- [[req:async.suspending.positions]] In async mode, a suspending await expression MUST be accepted, and evaluated as specified in this chapter, in: expression tags, including those inside elements of `svelte:head` (such as `title`); attribute values, spread attributes, `class:` and `style:` directives, including the attributes of `svelte:window`, `svelte:document`, `svelte:body` and `svelte:boundary`; props of components; the `this` attribute of `svelte:element`; the expressions of `{#if}`, `{:else if}`, `{#each}`, `{#key}` and `{#await}` blocks (the last with the special semantics of [[ref:async.expr.await-block]]); `{@html}` tags; arguments of `{@render}` tags; and the initializers of `{@const}` tags.

> NOTE: The reference implementation also accepts a suspending await expression in the key expression of an `{#each}` block, but generates invalid client code for it. This specification does not define the behavior of such a key.

## Static semantics: early errors {#sec-async-enabling-early-errors}

The following rules apply to every suspending await expression of a component (and, for the `$derived` rule, of a module). They are checked in this order, so a component that violates several reports the first.

- [[req:async.enable.required-tla]] It is a compile error with code `experimental_async` if the instance script contains a suspending await expression that is not inside a `$derived(...)` argument (a top-level `await`, or a top-level `for await` statement) and the `experimental.async` option is not `true`.
- [[req:async.enable.required-derived]] It is a compile error with code `experimental_async` if the argument of a `$derived(...)` call, in a component or in a `.svelte.js`/`.svelte.ts` module, contains a suspending await expression and the `experimental.async` option is not `true`.
- [[req:async.enable.required-template]] It is a compile error with code `experimental_async` if a template expression contains a suspending await expression and the `experimental.async` option is not `true`.
- [[req:async.enable.order]] When the `experimental.async` option is not `true`, the `experimental_async` error MUST be reported for a suspending await expression even if the component is in legacy mode.
- [[req:async.enable.runes-only]] It is a compile error with code `legacy_await_invalid` if a component that is not in runes mode (see [[ref:sec-mode-determination]]) contains a suspending await expression, even when the `experimental.async` option is `true`.
- [[req:async.enable.illegal-directive]] It is a compile error with code `illegal_await_expression` if a suspending await expression appears in the expression of a `use:`, `transition:`, `in:`, `out:` or `animate:` directive, in an attachment (`{@attach ...}`), or in the body of a getter or setter of a function binding (`bind:x={get, set}`) that is an arrow function. (A plain binding expression that is an `await` expression is not a valid binding target and is rejected with `bind_invalid_expression` instead.) For a function binding, an `await` directly in the body of an arrow-function getter or setter counts, even when that arrow function is async. An `await` in a getter or setter written as a function expression (`async function (v) { ... }`) does not count, and neither does an `await` inside a function nested in the expression (for example, an async action parameter, an async attachment function, or a function declared inside the body of an arrow-function setter).

- [[req:async.enable.non-suspending]] An `await` in an async function of the instance script, in an async function in the template, in a `$derived.by` callback or in the module script is not a suspending await expression and MUST NOT cause any of the errors above, whatever the value of `experimental.async`.

> NOTE: The reference implementation does not treat a top-level `for await` statement as suspending: with and without the option, it accepts it and generates client and server code that is not valid JavaScript (a `for await` statement in a function that is not async). This is a defect of the reference implementation, present since top-level `await` was introduced (sveltejs/svelte#15844, commit 0672e4822): its analysis handles only `AwaitExpression` nodes, both for the error and for the split of the instance script into steps. The message of `experimental_async` and the documentation make no exception for `for await` at the top level of a component, and a `for await` statement that has an `await` expression in its body is rejected without the option and compiled to a valid step with it. This specification requires the `experimental_async` error without the option; that this is the code is inferred from its documentation. Whether a top-level `for await` is to be supported with the option is undecided upstream (review of sveltejs/svelte#16521: "we need to decide whether we separately want to handle `for await` at the top level of components"), so the behavior with the option is left undefined.

## Runtime semantics: the runtime async mode {#sec-async-runtime-mode}

Code compiled in async mode marks the runtime as being in async mode when it is loaded. Once marked, the runtime stays in async mode for the rest of the program. The client behaviors specified in this chapter, and the differences of async mode listed in [[ref:sec-async-order]], apply when the runtime is in async mode.

If the runtime is not in async mode, `fork(fn)` and `hydratable(...)` MUST throw a runtime error with code `experimental_async_required`.

> NOTE: Since the mode is a property of the whole runtime instance, a program that mixes components compiled with and without `experimental.async` runs all of them in async mode once any async component has been loaded. The conformance suite cannot test `experimental_async_required`, because its tests share a runtime instance per process.
