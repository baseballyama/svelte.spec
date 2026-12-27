---
id: sec-state-snapshot
title: The $state.snapshot rune
---

`$state.snapshot(value)` returns a copy of `value` in which the arrays and plain objects that Clone copies ([[ref:sec-snapshot-clone]]) are new objects with no state proxies, and which does not change when the state of those objects changes. The entries of a `Map` or `Set`, an `EventTarget` and values that cannot be cloned are kept as they are, so a snapshot can contain a state proxy, for example as the value of a `Map` entry ([[ref:state.snapshot.map-set]]). It may be used in any expression position of a component in runes mode or of a Svelte module, and takes exactly one argument ([[ref:sec-runes-early-errors]]).

- [[req:state.snapshot.anywhere]] A rune call of `$state.snapshot` MUST be accepted in any expression position: a variable initializer, an argument, an expression statement, a template expression, a nested function.

## Runtime semantics {#sec-state-snapshot-runtime}

Evaluating `$state.snapshot(e)` evaluates `e` to a value `v` and returns `Snapshot(v, warn)`, where `warn` is true in development mode unless the rune call is covered by a `svelte-ignore state_snapshot_uncloneable` comment ([[ref:sec-svelte-ignore]]), and false otherwise. The same operation is used on the client and on the server.

### Snapshot ( value, warn ) {#sec-snapshot}

```algorithm
Snapshot(value, warn)
1. Let uncloned be a new empty List of Strings.
2. Let copy be Clone(value, a new empty Map, "", uncloned, null).
3. If warn is true and uncloned is not empty, emit a runtime warning with code state_snapshot_uncloneable.
4. Return copy.
```

### Clone ( value, cloned, path, uncloned, original ) {#sec-snapshot-clone}

```algorithm
Clone(value, cloned, path, uncloned, original)
1. If value is an Object and IsCallable(value) is false, then
   a. If cloned has an entry for value, return that entry's value.
   b. If ! OrdinaryHasInstance(%Map%, value) is true, return ? Construct(%Map%, « value ») (entries are not cloned).
   c. If ! OrdinaryHasInstance(%Set%, value) is true, return ? Construct(%Set%, « value ») (elements are not cloned).
   d. If ! IsArray(value) is true, then
      i. Let copy be a new Array whose length is value.length.
      ii. Add an entry value → copy to cloned, and an entry original → copy if original is not null.
      iii. For each integer i from 0 to value.length - 1, if ! HasProperty(value, ToString(i)) is true, set copy[i] to Clone(? Get(value, i), cloned, path + "[i]", uncloned, null).
      iv. Return copy.
   e. If ! value.[[GetPrototypeOf]]() is %Object.prototype%, then
      i. Let copy be OrdinaryObjectCreate(%Object.prototype%).
      ii. Add an entry value → copy to cloned, and an entry original → copy if original is not null.
      iii. For each key k of ? EnumerableOwnProperties(value, key), perform ! CreateDataPropertyOrThrow(copy, k, ? Clone(? Get(value, k), cloned, path + "." + k, uncloned, null)); a key `__proto__` thus becomes an own property and does not set the prototype.
      iv. Return copy.
   f. If ! OrdinaryHasInstance(%Date%, value) is true, perform ? Invoke(value, "getTime") (which reads the signals of a `SvelteDate`, [[ref:sec-sveltedate]]) and return ? StructuredClone(value) (for an object with a [[DateValue]] internal slot, a new Date with the same time value).
   g. If IsCallable(? Get(value, "toJSON")) is true, then
      i. Return Clone(? Invoke(value, "toJSON"), cloned, path + ".toJSON()", uncloned, value).
2. If value is an EventTarget, return value.
3. Let result be StructuredClone(value), the structured clone of value as specified by HTML (structuredClone).
4. If result is an abrupt completion, then
   a. Append path to uncloned.
   b. Return value.
5. Return result.
```

When a getter or a trap of a user Proxy changes an array while step 1.d copies it, whether the elements added or removed by the change are part of the copy is implementation-defined, and so is the order of the [[HasProperty]] and [[Get]] operations on the elements (Annex E).

`path` and `uncloned` are only used for the warning; how the warning reports the paths is implementation-defined.

- [[req:state.snapshot.copy]] For a state proxy of a plain object or array, `$state.snapshot` MUST return a new plain object or array (not a state proxy) whose properties are the snapshots of the current values; later changes to the state do not change the snapshot.
- [[req:state.snapshot.plain-objects]] Plain objects and arrays that are not state proxies are copied too. Only own enumerable string-keyed properties are copied; accessor properties are copied as data properties with the value returned by the getter. The copy is not frozen. An own property named `__proto__` is copied as an own property like any other.
- [[req:state.snapshot.array-holes]] Holes of an array are preserved: an index that the array does not have is not a property of the copy, and the copy has the same length.
- [[req:state.snapshot.cycles]] Cycles are preserved: an array or plain object, or an object replaced by such a value of its `toJSON()`, that is reached again during the same snapshot yields the same copy. A `Map`, `Set` or `Date`, and an object that is structured-cloned, is copied each time it is reached.
- [[req:state.snapshot.map-set]] A `Map` or `Set` is copied shallowly: the copy is a new `Map` or `Set` whose entries are the same values as in the original.
- [[req:state.snapshot.map-set-detection]] A value is copied as a `Map` or `Set` if `%Map%.prototype` or `%Set%.prototype` is on its prototype chain (`value instanceof Map`, `value instanceof Set` in the realm of the runtime), and the copy is made by `new Map(value)` or `new Set(value)`, so that errors thrown while iterating `value` propagate: `$state.snapshot(Object.create(Map.prototype))` throws a `TypeError`. A `Map` or `Set` of another realm is not detected by this step and is structured-cloned.
- [[req:state.snapshot.date]] A `Date` is copied to a new `Date` with the same time value. As for `Map` and `Set` ([[ref:state.snapshot.map-set-detection]]), a value is taken as a `Date` if `%Date%.prototype` of the realm of the runtime is on its prototype chain, and an exception of its `getTime` method propagates: `$state.snapshot(Object.create(Date.prototype))` throws a `TypeError`. A `Date` of another realm is replaced by the value of its `toJSON()` ([[ref:state.snapshot.tojson]]).
- [[req:state.snapshot.tojson]] An object that is not a function, plain object, array, `Map`, `Set` or `Date` and has a callable `toJSON` property (also if it is an `EventTarget`) is replaced by the snapshot of the value returned by `toJSON()`.
- [[req:state.snapshot.plain-tojson]] A `toJSON` property of a plain object is not called by `$state.snapshot`: it is copied like any other property.
- [[req:state.snapshot.structured-clone]] Other objects (class instances without `toJSON`, objects with a `null` prototype, typed arrays, errors) and primitives are cloned with the HTML structured clone algorithm; for example a class instance becomes a plain object with its own enumerable data properties.
- [[req:state.snapshot.event-target]] An `EventTarget` without a callable `toJSON` property (for example a DOM element) is returned as is, without a warning. One with a callable `toJSON` property is replaced as [[ref:state.snapshot.tojson]] specifies.
- [[req:state.snapshot.uncloneable]] A value that cannot be structured-cloned (a function, also one with a `toJSON` property, a symbol, or an object containing one) is returned as is at its position in the copy.
- [[req:state.snapshot.warning]] In development mode, if one or more values could not be cloned during a snapshot, the runtime MUST emit exactly one warning with code `state_snapshot_uncloneable` for that snapshot.
- [[req:state.snapshot.warning-prod]] In production mode, `$state.snapshot` MUST NOT emit `state_snapshot_uncloneable`.
- [[req:state.snapshot.warning-ignored]] A rune call of `$state.snapshot` preceded by a `svelte-ignore state_snapshot_uncloneable` comment MUST NOT emit `state_snapshot_uncloneable`.
- [[req:state.snapshot.tracking]] Taking a snapshot of a state proxy in a reaction reads every property it copies, so the reaction depends on them.
- [[req:state.snapshot.server-declaration]] On the server, `$state.snapshot(e)` MUST return `Snapshot(v, warn)` also when it is the initializer of a variable declaration.

> NOTE: The server compiler of the reference implementation translates `let s = $state.snapshot(e)` (a declaration whose initializer is the rune call) to `let s = e`, without copying, while `$state.snapshot(e)` in any other position is copied. On the server, a snapshot declared that way is therefore the object itself, and later mutations of it are visible through the "snapshot". This is a bug: sveltejs/svelte#12413 (8d3c0266c) made the server copy ("use same cloning approach between server and client") because an uncopied snapshot is "the opposite of what 'snapshot' implies", but it only changed the visitor of call expressions, and the list of runes passed through by the server visitor of declarations lacks `$state.snapshot`, which the client's list has. The same gap was fixed for `$state.eager` on the client (sveltejs/svelte#18808, sveltejs/svelte#18809), and sveltejs/svelte#18996 (commit 4994d2464, svelte 5.61.1) fixed it for `$state.snapshot` on the server. The test `04-state/snapshot-server-declaration` is an expected failure of the reference implementation.
