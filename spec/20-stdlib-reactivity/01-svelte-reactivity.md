---
id: sec-svelte-reactivity
title: The svelte/reactivity module
---

The module `svelte/reactivity` exports the following bindings:

| Export | Kind | Clause |
|---|---|---|
| `SvelteMap` | class | [[ref:sec-sveltemap]] |
| `SvelteSet` | class | [[ref:sec-svelteset]] |
| `SvelteDate` | class | [[ref:sec-sveltedate]] |
| `SvelteURL` | class | [[ref:sec-svelteurl]] |
| `SvelteURLSearchParams` | class | [[ref:sec-svelteurlsearchparams]] |
| `MediaQuery` | class | [[ref:sec-mediaquery]] |
| `createSubscriber` | function | [[ref:sec-createsubscriber]] |

- [[req:lib.reactivity.exports]] The module `svelte/reactivity` MUST export the bindings `SvelteMap`, `SvelteSet`, `SvelteDate`, `SvelteURL`, `SvelteURLSearchParams`, `MediaQuery` and `createSubscriber`, in both variants.

## Reactive built-ins {#sec-reactive-builtins}

`SvelteMap`, `SvelteSet`, `SvelteDate`, `SvelteURL` and `SvelteURLSearchParams` are subclasses of `Map`, `Set`, `Date`, `URL` and `URLSearchParams`. In the client variant, they override the methods and accessors of the built-in prototype so that **reading** an instance in a reaction makes the reaction depend on what was read, and **writing** an instance invalidates the reactions that read something the write changed. Each clause lists which reads depend on which writes; a read that is not listed as reactive is a plain read of the built-in.

The requirements of this chapter that a reaction depends on an instance, or re-runs when the instance changes, are about instances that the current run of the reaction did not create. A run does not depend on an instance that it created itself, including one that a method returned to it, such as the result of `union` of a `SvelteSet` ([[ref:sec-stdlib-reactivity-creation-run]]).

The values held by an instance are not made deeply reactive: they are stored as given, never passed through `CreateStateProxy`.

- [[req:lib.reactivity.builtins.subclass]] In the client variant, an instance of `SvelteMap`, `SvelteSet`, `SvelteDate`, `SvelteURL` or `SvelteURLSearchParams` MUST be `instanceof` the corresponding built-in constructor, and the built-in methods called on it with `Function.prototype.call` MUST operate on its contents.
- [[req:lib.reactivity.builtins.shallow]] Values stored in a `SvelteMap` or `SvelteSet` MUST be stored as given and MUST NOT be made reactive: mutating a property of a stored object that is not itself reactive (such as a state proxy, [[ref:sec-state-proxies]]) MUST NOT invalidate any reaction.
- [[req:lib.reactivity.builtins.untracked]] A read made while IsTrackingContext() is false (outside any reaction, or inside `untrack`) MUST return the same result as in a reaction but MUST NOT record a dependency.
- [[req:lib.reactivity.builtins.iterators]] `keys()`, `values()`, `entries()` and `[Symbol.iterator]()` of a `SvelteMap` or a `SvelteSet` MUST return an iterator created by the corresponding method of `Map.prototype` or `Set.prototype` (an object whose prototype is %MapIteratorPrototype% or %SetIteratorPrototype%), in both variants; for example, converting it to a string gives `[object Map Iterator]` or `[object Set Iterator]`.

> NOTE: A reaction re-runs when any source it read changes. The algorithms below therefore specify, for every method, which internal sources it reads with Get and which it writes. Reading an instance outside a reaction performs the same Get operations, which record no dependency there ([[ref:sec-get]]). A Get of a derived outside a reaction still evaluates the derived if a dependency changed, which can give it a new version: for a `SvelteDate`, such a read can decide whether a reaction that read the same method re-runs ([[ref:lib.reactivity.date.getter-read-between]]).

### Brand checks {#sec-reactive-builtins-brand}

In the algorithms of the following clauses, *O* is the `this` value. A method or accessor whose steps refer to an internal slot of *O* that is specific to its class (such as [[VersionSource]]) first performs ? RequireInternalSlot(*O*, that slot), which throws a `TypeError` if *O* was not created by the class's constructor. Methods whose steps only invoke other methods of *O* (for example `SvelteMap.prototype[@@iterator]`) perform no such check.

- [[req:lib.reactivity.builtins.brand]] Calling an overriding method of a class of this clause that refers to an internal slot of its class (for example `SvelteMap.prototype.get` or `SvelteSet.prototype.add`) with a `this` value that is a plain instance of the built-in MUST throw a `TypeError`.
