---
id: sec-state-dev-diagnostics
title: Development-mode diagnostics for state
---

In development mode, the client runtime and the code produced by the compiler emit runtime warnings for common mistakes with state proxies. None of these warnings changes the result of the operation that triggers it. In production mode, and on the server, none of them is emitted.

- [[req:state.dev.production]] In production mode the runtime warnings of this clause MUST NOT be emitted.

## Proxy equality {#sec-state-dev-equality}

A state proxy and its target are different values ([[ref:state.proxy.identity]]), so comparing a proxy with the object it was created from is false. Let `Unwrap(v)` be `v.[[Target]]` if `v` is a state proxy, and `v` otherwise.

- [[req:state.dev.equality-operator]] In development mode, when an equality expression with operator `===`, `!==`, `==` or `!=` in a component or Svelte module is evaluated on the client, and its result differs from the result of the same operator applied to `Unwrap(left)` and `Unwrap(right)`, the runtime MUST emit a warning with code `state_proxy_equality_mismatch`. The value of the expression is unchanged.
- [[req:state.dev.equality-array-methods]] In development mode on the client, once a component has been mounted or hydrated, when `Array.prototype.indexOf`, `lastIndexOf` or `includes` does not find a value, but an element of the searched range is a state proxy whose target is that value, the runtime MUST emit a warning with code `state_proxy_equality_mismatch`. The result of the method is unchanged.

> NOTE: The reference implementation replaces the three `Array.prototype` methods globally in development mode, so the check also applies to code that is not compiled by Svelte.

## Logging state {#sec-state-dev-console}

- [[req:state.dev.console-log]] In development mode on the client, when a call of a method `debug`, `dir`, `error`, `group`, `groupCollapsed`, `info`, `log`, `trace` or `warn` of the global `console` in a component or Svelte module receives an argument that is a state proxy, the runtime MUST emit a warning with code `console_log_state`. The original call still happens with the original arguments.
- [[req:state.dev.console-log-no-proxy]] A `console` call whose arguments contain no state proxy MUST NOT emit `console_log_state`.

The runtime MAY additionally log a snapshot of the arguments; whether and how it does is implementation-defined ([[ref:sec-annex-e-04-state]]).

## Stale assignment values {#sec-state-dev-assignment-value-stale}

The value of an assignment to a property of a state proxy is the right operand, not the proxy stored in the property ([[ref:state.proxy.set-assignment-value]]). Code such as `(obj.items ??= []).push(x)` therefore changes an array that is not the one stored in the state.

- [[req:state.dev.assignment-value-stale]] In development mode on the client, when an assignment expression with operator `=`, `&&=`, `||=` or `??=` whose target is a member expression is evaluated in a component or Svelte module, its value is used (it is not the expression of an expression statement), and after the assignment the value of the property is a state proxy different from the value of the assignment expression, the runtime MUST emit a warning with code `assignment_value_stale`.
- [[req:state.dev.assignment-value-stale-statement]] An assignment that is the expression of an expression statement, the body of an arrow function used as an event attribute (`onclick={() => (obj.x = {})}`), or part of a `bind:` directive MUST NOT emit `assignment_value_stale`.

## Ownership {#sec-state-dev-ownership}

A component that receives a state proxy as a prop does not own it. Mutating it, or binding it to a child, without the parent having bound it, is discouraged.

A prop `k` of a component instance `c` is **bound or unset** if the parent passes `k` with `bind:` (so the props object has a setter for `k`), if `k` is not passed at all, or if `c` was instantiated by `mount` or `hydrate` with a props object that is a state proxy and has `k`.

- [[req:state.dev.ownership-mutation]] In development mode on the client, when a component instance assigns or updates a property reached from one of its props `k` (for example `object.count += 1` where `object` is a prop), `k` is not bound or unset, the instance has a parent component, and every object along the member path (starting with the value of the prop) is a state proxy, the runtime MUST emit a warning with code `ownership_invalid_mutation`.
- [[req:state.dev.ownership-mutation-bound]] If the prop is passed with `bind:`, or the mutated value is not a state proxy (for example an instance of a class with state fields), `ownership_invalid_mutation` MUST NOT be emitted.
- [[req:state.dev.ownership-binding]] In development mode on the client, when a component instance passes its prop `k` to a child component with `bind:`, `k` is not bound or unset, the instance has a parent component, and the value of `k` is a state proxy, the runtime MUST emit a warning with code `ownership_invalid_binding`.
- [[req:state.dev.ownership-ignore]] A `svelte-ignore ownership_invalid_mutation` comment before the mutating expression, or `svelte-ignore ownership_invalid_binding` before the child component, MUST suppress the corresponding warning.
