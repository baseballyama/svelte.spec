---
id: sec-props-bindable-host-inspect
title: $props, $bindable, $host and $inspect
---

This chapter specifies the runes through which a component receives its inputs and exposes development-time diagnostics:

- `$props()` declares the props of a component ([[ref:sec-props-rune]]);
- `$props.id()` produces an identifier unique to a component instance ([[ref:sec-props-id]]);
- `$bindable()` marks a prop as bindable and gives it a fallback ([[ref:sec-bindable-rune]]);
- `$host()` returns the host element of a custom element component ([[ref:sec-host-rune]]);
- `$inspect(...)` and `$inspect(...).with(callback)` observe values in development mode ([[ref:sec-inspect-rune]]);
- `$inspect.trace(label)` traces the re-execution of a function in development mode ([[ref:sec-inspect-trace]]).

All of these runes are ECMAScript call expressions. Which call expressions are rune calls, and the resulting rune name (such as `$props.id` or `$inspect().with`), is determined by [[ref:sec-rune-references]]. A call whose callee identifier resolves to a declared binding is not a rune call; in particular, declaring a variable named `props` makes `$props` a store subscription ([[ref:sec-store-subscriptions]]). The runes of this chapter are available only in runes mode ([[ref:sec-mode-determination]]); this chapter describes their meaning in runes mode.

## Shared conventions {#sec-props-conventions}

**Development mode** ([[ref:sec-term-development-mode]]) means that the component or module was compiled with the `dev` compile option set to `true` ([[ref:sec-compile-options]]). **Production mode** means that it was not.

The **props object** of a component instance is the object passed as the props of `InstantiateComponent(component, props, anchor)` ([[ref:sec-component-instantiation]]). It is created by the parent component (one property per attribute, with accessor properties for dynamic values and accessor properties with a setter for `bind:` directives, see [[ref:sec-component-props-object]]), or passed to `mount`, `hydrate` or `render` ([[ref:sec-mount]], [[ref:sec-api-hydrate]], [[ref:sec-api-render]]). The props object may also carry implementation-reserved properties whose keys start with `$$`; these are never observable through the props declared by `$props()`.

A property *key* of the props object is **bound** if the parent passed it with a `bind:` directive. Precisely, IsBoundProp(*P*, *key*) is true if ? *P*.[[GetOwnProperty]](*key*) is an accessor property descriptor with a `set` function, or if *P* is a state proxy ([[ref:sec-state-proxies]]) and ? HasProperty(*P*, *key*) is true. An inherited accessor does not make a key bound.

- [[req:props.bound.own-setter]] An own accessor property with a setter on the props object (for example one passed to `mount`) makes its key bound: assigning a bindable prop calls the setter. An accessor with a setter inherited from the prototype of the props object does not: assigning the prop is a local assignment and the setter is not called.
- [[req:props.bound.state-proxy]] When the props object is a state proxy (for example `mount(C, { props: $state({ value: 1 }) })`), assigning a bindable prop whose key the proxy has sets that property of the proxy. Assigning a bindable prop whose key the proxy does not have is a local assignment and does not add the property.

The argument checks shared by all runes (`rune_invalid_spread`, `rune_invalid_arguments`, `rune_invalid_arguments_length`) are defined in [[ref:sec-runes-early-errors]]. The clauses of this chapter restate them for each of their runes. For every rune of this chapter except `$inspect`, a spread argument is rejected with `rune_invalid_spread`.

- [[req:props.early.spread-precedence]] When a call of `$props`, `$props.id`, `$bindable`, `$host` or `$inspect.trace` has a `SpreadElement` argument, the compiler MUST report `rune_invalid_spread` even if the call also violates another early error of this chapter (for example its placement or location, or, for `$host`, the requirement that the component is a custom element): the spread check precedes the other checks of the call.

> NOTE: This rule orders the checks of the call only. When the binding pattern of the declaration violates an early error too (`let [a] = $props(...[])`), which of the codes is reported is implementation-defined (Annex E); the reference implementation reports the one of the pattern.
