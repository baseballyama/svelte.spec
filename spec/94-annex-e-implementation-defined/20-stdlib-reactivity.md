---
id: sec-annex-e-20-stdlib-reactivity
title: 'Standard library: svelte/reactivity, svelte/reactivity/window, svelte/store'
---

## Implementation-defined aspects of the reactivity and store modules {#sec-annex-e-20-stdlib-reactivity-list}

- How an implementation selects the client or the server variant of `svelte/reactivity` and `svelte/store`, and how `svelte/reactivity/window` determines whether it runs in a browser. The reference implementation uses the `browser` package export condition ([[ref:sec-stdlib-reactivity-variants]], [[ref:sec-svelte-reactivity-window]]).
- Whether `SvelteMap.prototype.set` re-runs the reactions that depend on the set of keys when it does not add a key: when it changes the value of an existing key (whether or not a reaction has read that key individually, step 8.b), or when it writes an existing key that has no key source (step 7) ([[ref:sec-sveltemap-set]]).
- Whether `SvelteURLSearchParams.prototype.sort` re-runs dependent reactions when it leaves the order of the entries unchanged ([[ref:sec-svelteurlsearchparams-sort]]).
- Whether the property `current` of the objects of `svelte/reactivity/window` and of `MediaQuery` instances is an own property or inherited from a prototype, and what that prototype is ([[ref:sec-createreactivevalue]]).
- The labels that the implementation attaches to the internal sources of the classes of `svelte/reactivity`, of `createSubscriber` and of `devicePixelRatio` in development mode, as shown by `$inspect.trace` ([[ref:sec-svelte-reactivity]]).
- Whether stores created by different copies of the implementation in the same realm (for example the client and the server variant) share the store notification queue ([[ref:sec-store-notification-queue]]).
- The state of the store notification queue, and therefore whether later writes to any store deliver notifications, after a subscriber callback threw ([[ref:sec-store-notification-queue]]).
- The behavior of a store created by `writable` or `readable` whose start function threw ([[ref:sec-storesubscribe]]).
- The behavior of `fromStore` with a store whose `subscribe` returns an object with an `unsubscribe` method, when the last reaction stops depending on `current` ([[ref:sec-store-fromstore]]).
- When the subscription of a `createSubscriber` function ends, and so that of an object returned by `fromStore`, while only deriveds on which no effect depends have called *subscribe* ([[ref:lib.store.fromstore.reactive]]). The reference keeps it until such a derived is evaluated again or loses its last reader, also when that reader is a derived on which no effect depends: with `a = $derived(o.current)` and `b = $derived(on ? a : 0)` read outside effects, the subscription ends when `b` stops reading `a`.
- The message of the `Error` thrown by `derived` for a falsy store ([[ref:lib.store.derived.falsy]]).
- Whether the whole-set methods of `SvelteSet` (`forEach`, `isDisjointFrom`, `isSubsetOf`, `isSupersetOf`, `difference`, `intersection`, `symmetricDifference`, `union`) are own properties of `SvelteSet.prototype` before the first `SvelteSet` is constructed ([[ref:sec-svelteset-lazy-methods]]).
- Whether the reading and writing methods of `SvelteDate` are own properties of `SvelteDate.prototype` before the first `SvelteDate` is constructed, when the method names of the host's `Date.prototype` are enumerated, and whether a method added to `Date.prototype` later is overridden ([[ref:sec-sveltedate-lazy-methods]]).
- Whether `SvelteDate.prototype` has own properties other than `constructor` and the overrides of the reading and writing methods of `Date.prototype` ([[ref:lib.reactivity.date.other-properties]]).
- Whether a store returned by `toStore` that is started, or started again, after the effect that was active when `toStore` was called has been destroyed delivers later changes of the signals read by its get function ([[ref:sec-store-tostore]], [[ref:lib.store.tostore.update]]). The reference creates its effect root as a child of the destroyed effect, which is never traversed, so it does not.
