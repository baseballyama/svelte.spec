---
id: sec-stdlib-reactivity
title: 'Standard library: svelte/reactivity, svelte/reactivity/window, svelte/store'
---

This chapter specifies three public modules of the `svelte` package:

- `svelte/reactivity` ([[ref:sec-svelte-reactivity]]): reactive versions of the ECMAScript built-ins `Map`, `Set` and `Date` and of the URL Standard interfaces `URL` and `URLSearchParams`, the `MediaQuery` class, and the `createSubscriber` function;
- `svelte/reactivity/window` ([[ref:sec-svelte-reactivity-window]]): reactive views of properties of the global `window` object;
- `svelte/store` ([[ref:sec-svelte-store]]): the store implementations `writable`, `readable` and `derived`, the helpers `readonly` and `get`, and the bridges `toStore` and `fromStore` between stores and the reactivity model.

The functions and classes are specified in the style of the built-in objects of ECMA-262: each has a signature followed by the steps it performs. The reactivity model is that of [[ref:sec-reactivity]]: this chapter uses its sources (`CreateSource`), deriveds (`CreateDerived`), `Get`, `Set`, `CheckMutation`, `InternalSet`, `Untrack`, `CreateEffect`, the **active reaction** (`ActiveReaction`), the **active effect** (`ActiveEffect`), and the flag `Untracking`. How a component subscribes to a store with a `$name` reference is specified by [[ref:sec-store-subscriptions]].

## Client and server variants {#sec-stdlib-reactivity-variants}

Each of the modules `svelte/reactivity` and `svelte/store` has a **client variant** and a **server variant**. The server variant is the one that is used by code that runs as part of server rendering ([[ref:sec-ssr]]): the output of the compiler for `generate: 'server'` and the modules it imports. The client variant is used by everything else, in particular by the output of the compiler for `generate: 'client'`. Where this chapter does not say otherwise, a function or class behaves the same in both variants.

On the server there are no effects ([[ref:sec-reactivity-server]]), so the server variants do not track reads: the classes of `svelte/reactivity` behave like the built-ins they extend, and the stores of `svelte/store` notify their subscribers synchronously as on the client.

- [[req:lib.reactivity.variants.server-builtins]] In the server variant, `SvelteMap`, `SvelteSet`, `SvelteDate`, `SvelteURL` and `SvelteURLSearchParams` MUST construct objects that behave as instances of `Map`, `Set`, `Date`, `URL` and `URLSearchParams` respectively (`instanceof` the built-in is true and every method has the behavior of the built-in method).

How an implementation selects the variant of a module (the reference implementation uses the `browser` package export condition) is implementation-defined. `svelte/reactivity/window` has a single variant whose values detect whether they run in a browser ([[ref:sec-svelte-reactivity-window]]).

## Common abstract operations {#sec-stdlib-reactivity-common}

### CreateUnownedSource ( v ) {#sec-createunownedsource}

```algorithm
CreateUnownedSource(v)
1. Let source be a new source with [[Value]] v, [[Version]] 0, [[Equals]] StrictEquals, [[Reactions]] a new empty List, [[IsError]] false.
2. Return source.
```

CreateUnownedSource is CreateSource ([[ref:sec-createsource]]) without its step 3: the new source never becomes an owned source of the active reaction ([[ref:sec-reactivity-owned-sources]]).

### IncrementSource ( source ) {#sec-incrementsource}

```algorithm
IncrementSource(source)
1. Assert: source.[[Value]] is a Number.
2. Perform InternalSet(source, source.[[Value]] + 1).
```

IncrementSource writes a new value to a source whose value is only a counter, so every reaction that depends on it is invalidated. It does not perform CheckMutation: the methods that call it perform CheckMutation themselves before they change any state.

### IsTrackingContext ( ) {#sec-istrackingcontext}

```algorithm
IsTrackingContext()
1. If ActiveReaction is null, return false.
2. If Untracking is true, return false.
3. Return true.
```

IsTrackingContext returns the value of `$effect.tracking()` ([[ref:sec-effect-tracking]]).

### Creation runs {#sec-stdlib-reactivity-creation-run}

The **current run** is the execution of the function of ActiveReaction that is in progress (a run of a derived's [[Fn]] or of an effect's function, [[ref:sec-updatereaction]]), or none when ActiveReaction is null. Each run is distinct from every other run, including other runs of the same reaction. The **creation run** of an object is the current run at the time the object was created.

### CreateInstanceSource ( object, v ) {#sec-createinstancesource}

```algorithm
CreateInstanceSource(object, v)
1. Let source be CreateUnownedSource(v).
2. Let run be object.[[CreationRun]].
3. If run is not none, run is in progress, and the reaction of run is a derived or experimental async mode is off, append source to the owned sources of run ([[ref:sec-reactivity-owned-sources]]).
4. Return source.
```

A run is in progress also while a run nested in it is the current run, for example that of a derived that it reads or of an effect that it creates. The source is then owned by the creation run, not by the nested run.

The per-key sources of `SvelteMap` and `SvelteSet` are created with CreateInstanceSource. While the reaction run that created a collection is still in progress, the collection behaves like local state of that run: reading it does not make the run depend on it, and writing it is not an unsafe mutation ([[ref:reactivity.set.unsafe-mutation.owned]]) and does not invalidate the run.

- [[req:lib.reactivity.owned.derived]] A `SvelteMap`, `SvelteSet`, `SvelteDate`, `SvelteURL` or `SvelteURLSearchParams` created while a derived is evaluated MUST be writable during that evaluation without throwing `state_unsafe_mutation`.
- [[req:lib.reactivity.owned.effect]] Outside experimental async mode, an effect that creates a `SvelteMap`, `SvelteSet`, `SvelteDate`, `SvelteURL` or `SvelteURLSearchParams` (including the `searchParams` object of a `SvelteURL` it creates), reads it (itself, or through a derived that it reads) and then writes it during the same run MUST NOT be scheduled to run again because of those writes.
- [[req:lib.reactivity.unsafe-mutation]] Calling a mutating method of an instance of a class of `svelte/reactivity` that was created outside the reaction MUST throw a runtime error with code `state_unsafe_mutation` when it is called, outside `untrack`, while a derived is evaluated, while a block effect evaluates its expression ([[ref:reactivity.set.unsafe-mutation.block]]) or while an async reaction runs up to its first `await` ([[ref:sec-async]]), as a write to a source does ([[ref:sec-checkmutation]]). The instance is not changed. Because CheckMutation returns at step 3 when the runes flag is false, the same calls made while a block effect of a component that is not in runes mode evaluates its expression MUST NOT throw.
