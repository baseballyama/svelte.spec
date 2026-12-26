---
id: sec-state-dev-diagnostics
title: Development-mode diagnostics for state
---

In development mode, the client runtime and the code produced by the compiler emit runtime warnings for common mistakes with state proxies. None of these warnings changes the result of the operation that triggers it. In production mode, and on the server, none of them is emitted.

- [[req:state.dev.production]] In production mode the runtime warnings of this clause MUST NOT be emitted.

## Proxy equality {#sec-state-dev-equality}

A state proxy and its target are different values ([[ref:state.proxy.identity]]), so comparing a proxy with the object it was created from is false.

### Unwrap ( v ) {#sec-unwrap}

```algorithm
Unwrap(v)
1. If v is an Object and ? IsStateProxy(v) is true, then
   a. Let P be the state proxy that v is or that its [[HasProperty]] reached ([[ref:sec-isstateproxy]]).
   b. Return P.[[Target]].
2. Return v.
```

- [[req:state.dev.equality-operator]] In development mode, when an equality expression with operator `===`, `!==`, `==` or `!=` in a component or Svelte module is evaluated on the client, and its result differs from the result of the same operator applied to `Unwrap(left)` and `Unwrap(right)`, the runtime MUST emit a warning with code `state_proxy_equality_mismatch`. The value of the expression is unchanged.
- [[req:state.dev.equality-array-methods]] In development mode on the client, once a component has been mounted or hydrated, when `Array.prototype.indexOf`, `lastIndexOf` or `includes` called with a value `item` does not find it, but an element at a scanned index `i` satisfies `Unwrap(array[i]) === item`, the runtime MUST emit a warning with code `state_proxy_equality_mismatch`. The result of the method is unchanged.
- [[req:state.dev.equality-array-methods-range]] The scanned indices are: for `includes`, every index from 0 to `length - 1`, regardless of `fromIndex`; for `indexOf`, every index from `fromIndex` (default 0, used as given, so a negative `fromIndex` starts at 0) to `length - 1`; for `lastIndexOf`, every index from 0 to `fromIndex` (default `length - 1`, used as given, so a negative `fromIndex` scans no index).

> NOTE: In development mode, the reference implementation creates the state proxy of an array over an internal wrapper of the array instead of the array itself, and unwraps an array state proxy to that wrapper. Comparing an array state proxy with the array it was created from (`$state(arr) === arr`), or searching for that array in an array that contains the proxy, therefore emits no warning, while the same comparisons with a plain object do. This is a regression of sveltejs/svelte#16389 (6cf3a1934, first released in 5.36.3), which added the wrapper to batch `$inspect` and is not about comparisons: in the parent commit an array state proxy unwraps to the original array. The test `04-state/dev-equality-array-target` is an expected failure of the reference implementation.

> NOTE: The reference implementation replaces the three `Array.prototype` methods globally in development mode, so the check also applies to code that is not compiled by Svelte.

## Logging state {#sec-state-dev-console}

A **console call** is a `CallExpression` in a component or Svelte module whose callee is a `MemberExpression` whose object is the `Identifier` `console`, that identifier does not resolve to a binding ([[ref:sec-scoping]]), and whose property is an `Identifier` named `debug`, `dir`, `error`, `group`, `groupCollapsed`, `info`, `log`, `trace` or `warn` (written `console.log(...)`; the compiler does not distinguish `console[log](...)`, where `log` is an identifier, from it).

- [[req:state.dev.console-log]] In development mode on the client, when a console call receives an argument that is a state proxy, the runtime MUST emit a warning with code `console_log_state`. The original call still happens with the original arguments.
- [[req:state.dev.console-log-syntactic]] A call that is not a console call MUST NOT emit `console_log_state`, even if it calls a method of `console`: for example `console['log'](p)`, or `log(p)` after `const log = console.log`.
- [[req:state.dev.console-log-no-proxy]] A `console` call whose arguments contain no state proxy MUST NOT emit `console_log_state`.

The runtime MAY additionally log a snapshot of the arguments; whether and how it does is implementation-defined ([[ref:sec-annex-e-04-state]]).

## Stale assignment values {#sec-state-dev-assignment-value-stale}

The value of an assignment to a property of a state proxy is the right operand, not the proxy stored in the property ([[ref:state.proxy.set-assignment-value]]). Code such as `(obj.items ??= []).push(x)` therefore changes an array that is not the one stored in the state.

- [[req:state.dev.assignment-value-stale]] In development mode on the client, when an assignment expression with operator `=`, `&&=`, `||=` or `??=` whose target is a member expression is evaluated in a component or Svelte module, its value is used (it is not the expression of an expression statement), and after the assignment the value of the property is a state proxy different from the value of the assignment expression, the runtime MUST emit a warning with code `assignment_value_stale`. Whether it is emitted for an assignment that is the value of an attribute of a component element (`<B v={o.x = {}} />`), or the body of an arrow function that is such a value (`<B v={() => (o.x = {})} />`), is implementation-defined ([[ref:sec-annex-e-04-state]]).
- [[req:state.dev.assignment-value-stale-statement]] An assignment that is the expression of an expression statement, the body of an arrow function used as an event attribute (`onclick={() => (obj.x = {})}`) of an element, including `<svelte:window>`, `<svelte:document>`, `<svelte:body>` and `<svelte:element>`, or the body of an arrow function that is the getter or the setter of a `bind:` directive (`bind:value={() => obj.x, (v) => (obj.x = v)}`), and the assignment that a `bind:` directive itself performs (`bind:value={obj.x}`), MUST NOT emit `assignment_value_stale`.

> NOTE: The reference implementation emits the warning for the event attributes of `<svelte:window>`, `<svelte:document>` and `<svelte:body>`, and for the bindings of `<svelte:self>`: its exemptions do not list these elements. This is a defect (Annex F).

## Ownership {#sec-state-dev-ownership}

A component that receives a state proxy as a prop does not own it. Mutating it, or binding it to a child, without the parent having bound it, is discouraged.

The checks of this sub-clause apply to props declared by name in the `$props()` destructuring pattern ([[ref:sec-props-rune]]); they do not apply to a rest property of that pattern. A component instantiated by `mount` or `hydrate` has no parent component, whatever component's code called them. In the cases listed after [[ref:props.ownership.binding]], such as a prop that was assigned locally or a `bind:` of a renamed prop, whether the warnings are emitted is implementation-defined.

A prop `k` of a component instance `c` is **bound or unset** if the parent passes `k` with `bind:` (so the props object has a setter for `k`), or if `k` is not passed at all (for example when `c` uses the fallback of `$bindable(...)`).

- [[req:state.dev.ownership-mutation]] In development mode on the client, when a component instance evaluates an assignment or update expression whose target is a property reached from one of its props `k` (for example `object.count += 1` where `object` is a prop, or `renamed.count += 1` where the pattern is `{ object: renamed }` and `k` is `object`), `k` is not bound or unset, the value that the parent passes for `k` is not undefined, the instance has a parent component, and every object along the member path (starting with the value of the prop) is a state proxy, the runtime MUST emit a warning with code `ownership_invalid_mutation`.
- [[req:state.dev.ownership-rest]] Mutating an object reached through a rest property of the `$props()` pattern (`rest.object.count += 1`) MUST NOT emit `ownership_invalid_mutation`.

> NOTE: The reference implementation looks up the prop by the name of the local binding instead of the prop name. For a renamed prop (`let { object: renamed } = $props()`), it finds no prop named `renamed`, considers the prop unset, and never warns; if another prop has that name, the wrong prop is checked, so that a correctly bound renamed prop gives a false warning when the other prop is not bound. This is a bug: the validator of sveltejs/svelte#15678 (98d14ece6) receives the prop name separately from the local name and uses it in the message (`bind:%prop%`), so renamed props were meant to be handled, but only the local name is used for the lookup. The test `04-state/dev-ownership-mutation-renamed` is an expected failure of the reference implementation.
- [[req:state.dev.ownership-mutation-bound]] If the prop is passed with `bind:`, or the mutated value is not a state proxy (for example an instance of a class with state fields), `ownership_invalid_mutation` MUST NOT be emitted.
- [[req:state.dev.ownership-binding]] In development mode on the client, when a component instance passes its prop `k`, or a member expression whose innermost object is that prop (`bind:value={object.inner}`), to a child component with `bind:`, `k` is not bound or unset, the instance has a parent component, and the value of the bound expression is a state proxy, the runtime MUST emit a warning with code `ownership_invalid_binding`. A function binding (`bind:value={get, set}`) does not cause it.
- [[req:state.dev.ownership-ignore]] A `svelte-ignore ownership_invalid_mutation` comment before the mutating expression, or `svelte-ignore ownership_invalid_binding` before the child component, MUST suppress the corresponding warning.
