---
id: sec-effect-tracking
title: Tracking contexts
---

The rune `$effect.tracking()` tells whether the code that calls it runs in a **tracking context**, in which reads of reactive values become dependencies. It is used to implement abstractions that only subscribe to an external source when their value is tracked (see `createSubscriber` in [[ref:sec-stdlib-reactivity]]).

## Static semantics: early errors {#sec-effect-tracking-early-errors}

`$effect.tracking` takes no arguments ([[ref:state.rune.no-arguments]]). It has no placement restriction.

## Runtime semantics: client {#sec-effect-tracking-runtime-client}

Evaluating `$effect.tracking()` returns **true** if the active reaction is not null and the call is not inside `Untrack(fn)`, and **false** otherwise.

- [[req:effect.tracking]] `$effect.tracking()` MUST return `true` during the synchronous execution of the function of an `$effect` or `$effect.pre`, of a template expression, and of a derived (whatever reads it), and `false` at the top level of a component's instance script, in event handlers and other callbacks invoked outside a reaction, inside `untrack`, in teardown functions, in the function passed to `$effect.root`, and after the first `await` of an `async` effect function.

## Runtime semantics: server {#sec-effect-tracking-runtime-server}

On the server, `$effect.tracking()` evaluates to `false` everywhere ([[ref:effect.server]]).
