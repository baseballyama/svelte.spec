---
id: sec-sveltemap
title: SvelteMap
---

`SvelteMap` is a subclass of `Map` ([ECMA-262 Map objects](https://tc39.es/ecma262/#sec-map-objects)). In the client variant, an instance has the internal slots of a `Map` ([[MapData]]) and the following ones:

| Slot | Value |
|---|---|
| [[KeySources]] | a mapping from keys (compared with SameValueZero) to sources: the **key sources**. Every key of [[KeySources]] is a key of [[MapData]]. |
| [[VersionSource]] | a source holding a counter: written whenever the set of keys changes |
| [[SizeSource]] | a source holding the number of entries |
| [[CreationRun]] | the creation run of the instance ([[ref:sec-stdlib-reactivity-creation-run]]) |

In the server variant, `SvelteMap` behaves as `Map` ([[ref:lib.reactivity.variants.server-builtins]]).

## SvelteMap ( [ iterable ] ) {#sec-sveltemap-constructor}

```algorithm
SvelteMap(iterable)
1. If NewTarget is undefined, throw a TypeError exception.
2. Let map be ? OrdinaryCreateFromConstructor(NewTarget, "%SvelteMap.prototype%", « [[MapData]], [[KeySources]], [[VersionSource]], [[SizeSource]], [[CreationRun]] »).
3. Set map.[[MapData]] to a new empty List.
4. Set map.[[KeySources]] to a new empty mapping.
5. Set map.[[VersionSource]] to CreateSource(0).
6. Set map.[[SizeSource]] to CreateSource(0).
7. Set map.[[CreationRun]] to the current run.
8. In development mode, set iterable to ? Construct(%Map%, « iterable »).
9. If ToBoolean(iterable) is true, then
   a. For each value entry produced by iterating iterable with ? GetIterator(iterable, sync), do
      i. Let key and v be the first two values of the destructuring of entry by the array pattern [key, v] (undefined for a missing one); if the destructuring throws, close the iterator and propagate the exception.
      ii. Perform ! Call(%Map.prototype.set%, map, « key, v »).
   b. Set map.[[SizeSource]].[[Value]] to the number of entries of map.[[MapData]].
10. Return map.
```

The entries are added with the built-in `Map.prototype.set`, not the overriding method, so no source is written during construction. Step 8 validates the argument with the native constructor, whose exception propagates. In production mode the argument is not validated, and an argument outside the contract of `Map` is handled by step 9 alone.

- [[req:lib.reactivity.map.constructor]] `new SvelteMap(iterable)` MUST create a map with the entries of iterable, in order; `new SvelteMap()`, `new SvelteMap(undefined)` and `new SvelteMap(null)` MUST create an empty map.
- [[req:lib.reactivity.map.constructor-invalid]] `new SvelteMap(iterable)` MUST throw a `TypeError` when iterable is truthy and not iterable, or when one of its elements is not iterable and not an Object. In development mode it MUST throw a `TypeError` whenever `new Map(iterable)` does.
- [[req:lib.reactivity.map.constructor-unvalidated]] In production mode, the client variant MUST create an empty map when iterable is falsy (including `0`, `false`, `NaN` and `0n`), and MUST take the first two values of the iteration of an element as its key and value, so that the element `'ab'` adds the key `'a'` with the value `'b'`; it MUST throw a `TypeError` for an element that is not iterable, even an array-like object.

> NOTE: The validation is performed only in development mode by design: the reference implementation has the comment "If the value is invalid then the native exception will fire here" on a development-only construction (sveltejs/svelte#10803, commit fe3b3b463; sveltejs/svelte#14103, commit 9883e7078). The server variant is the native `Map` and always validates.

## Reading {#sec-sveltemap-reading}

### KeySource ( map, key ) {#sec-sveltemap-keysource}

```algorithm
KeySource(map, key)
1. If map.[[KeySources]] has an entry for key, return that source.
2. If map.[[MapData]] has no entry whose key is SameValueZero to key, return empty.
3. Let s be CreateInstanceSource(map, 0).
4. Add key → s to map.[[KeySources]].
5. Return s.
```

### SvelteMap.prototype.get ( key ) {#sec-sveltemap-get}

```algorithm
1. Let map be the this value.
2. Perform ? RequireInternalSlot(map, [[KeySources]]).
3. Let s be KeySource(map, key).
4. If s is empty, then
   a. Perform Get(map.[[VersionSource]]).
   b. Return undefined.
5. Perform Get(s).
6. Return the value of the entry of map.[[MapData]] whose key is SameValueZero to key.
```

### SvelteMap.prototype.has ( key ) {#sec-sveltemap-has}

```algorithm
1. Let map be the this value.
2. Perform ? RequireInternalSlot(map, [[KeySources]]).
3. Let s be KeySource(map, key).
4. If s is empty, then
   a. Perform Get(map.[[VersionSource]]).
   b. Return false.
5. Perform Get(s).
6. Return true.
```

- [[req:lib.reactivity.map.get-present]] A reaction that called `get(k)` or `has(k)` while `k` was a key of the map MUST re-run when the value of `k` is changed by `set` (to a value that is not IsStrictlyEqual to the previous one), when `k` is deleted, and when the map is cleared.
- [[req:lib.reactivity.map.get-present-isolated]] A reaction that only called `get(k)` or `has(k)` while `k` was a key of the map MUST NOT re-run when another key is added, deleted or changed.
- [[req:lib.reactivity.map.get-absent]] A reaction that called `get(k)` or `has(k)` while `k` was not a key of the map MUST re-run when a key is added to the map.

### ReadAllEntries ( map ) {#sec-sveltemap-readall}

```algorithm
ReadAllEntries(map)
1. Perform Get(map.[[VersionSource]]).
2. For each key k of map.[[MapData]], in order, if map.[[KeySources]] has no entry for k, add k → CreateInstanceSource(map, 0) to map.[[KeySources]].
3. For each source s of map.[[KeySources]], perform Get(s).
```

### SvelteMap.prototype.keys ( ) {#sec-sveltemap-keys}

```algorithm
1. Let map be the this value.
2. Perform ? RequireInternalSlot(map, [[KeySources]]).
3. Perform Get(map.[[VersionSource]]).
4. Return ! Call(%Map.prototype.keys%, map).
```

### SvelteMap.prototype.values ( ) {#sec-sveltemap-values}

```algorithm
1. Let map be the this value.
2. Perform ? RequireInternalSlot(map, [[KeySources]]).
3. Perform ReadAllEntries(map).
4. Return ! Call(%Map.prototype.values%, map).
```

### SvelteMap.prototype.entries ( ) {#sec-sveltemap-entries}

```algorithm
1. Let map be the this value.
2. Perform ? RequireInternalSlot(map, [[KeySources]]).
3. Perform ReadAllEntries(map).
4. Return ! Call(%Map.prototype.entries%, map).
```

### SvelteMap.prototype.forEach ( callbackfn [ , thisArg ] ) {#sec-sveltemap-foreach}

```algorithm
1. Let map be the this value.
2. Perform ? RequireInternalSlot(map, [[KeySources]]).
3. Perform ReadAllEntries(map).
4. Perform ? Call(%Map.prototype.forEach%, map, « callbackfn, thisArg »).
5. Return undefined.
```

### SvelteMap.prototype [ @@iterator ] ( ) {#sec-sveltemap-iterator}

```algorithm
1. Let map be the this value.
2. Return ? Invoke(map, "entries").
```

### get SvelteMap.prototype.size {#sec-sveltemap-size}

```algorithm
1. Let map be the this value.
2. Perform ? RequireInternalSlot(map, [[KeySources]]).
3. Perform Get(map.[[SizeSource]]).
4. Return the number of entries of map.[[MapData]].
```

- [[req:lib.reactivity.map.keys]] A reaction that called `keys()` MUST re-run when a key is added or deleted, and when a non-empty map is cleared.
- [[req:lib.reactivity.map.values]] A reaction that called `values()`, `entries()`, `forEach(...)` or iterated the map with `for...of` or spread MUST re-run when a key is added or deleted, when a non-empty map is cleared, and when the value of any key is changed.
- [[req:lib.reactivity.map.size]] A reaction that read `size` MUST re-run when the number of entries changes, and MUST NOT re-run when only the value of an existing key changes.

## Writing {#sec-sveltemap-writing}

### SvelteMap.prototype.set ( key, value ) {#sec-sveltemap-set}

```algorithm
1. Let map be the this value.
2. Perform ? RequireInternalSlot(map, [[KeySources]]).
3. Let s be the entry of map.[[KeySources]] for key, or empty if there is none.
4. Let previous be the value of the entry of map.[[MapData]] whose key is SameValueZero to key, or undefined if there is none.
5. Perform ? CheckMutation(map.[[VersionSource]]).
6. Perform ! Call(%Map.prototype.set%, map, « key, value »).
7. If s is empty, then
   a. Add key → CreateInstanceSource(map, 0) to map.[[KeySources]].
   b. Perform InternalSet(map.[[SizeSource]], the number of entries of map.[[MapData]]).
   c. Perform IncrementSource(map.[[VersionSource]]).
8. Else, if IsStrictlyEqual(previous, value) is false, then
   a. Perform IncrementSource(s).
   b. Optionally, perform IncrementSource(map.[[VersionSource]]).
9. Return map.
```

Step 7 also applies when key was already a key of the map but had no key source (nothing has read it individually). In that case, and in step 8.b, the increment of [[VersionSource]] only re-runs reactions that depend on the set of keys although the set of keys did not change. Whether an implementation performs it in these two cases is implementation-defined.

> NOTE: The reference implementation performs step 8.b unless every reaction of s is also a reaction of [[VersionSource]].

- [[req:lib.reactivity.map.set-same]] `set(k, v)` where `k` is a key whose value is IsStrictlyEqual to `v` MUST NOT re-run any reaction that read `get(k)`, `has(k)`, `size`, `values()` or `entries()`; the entry still takes the value `v` (so writing `-0` over `+0` changes the stored value without notification).
- [[req:lib.reactivity.map.set-nan]] Because values are compared with IsStrictlyEqual, `set(k, NaN)` where the value of `k` is `NaN` MUST re-run the reactions that read `get(k)`.
- [[req:lib.reactivity.map.set-returns]] `set` MUST return the map.

### SvelteMap.prototype.delete ( key ) {#sec-sveltemap-delete}

```algorithm
1. Let map be the this value.
2. Perform ? RequireInternalSlot(map, [[KeySources]]).
3. Let s be the entry of map.[[KeySources]] for key, or empty if there is none.
4. Perform ? CheckMutation(map.[[VersionSource]]).
5. Let deleted be ! Call(%Map.prototype.delete%, map, « key »).
6. If s is not empty, then
   a. Remove the entry for key from map.[[KeySources]].
   b. Perform InternalSet(s, -1).
7. If deleted is true, then
   a. Perform InternalSet(map.[[SizeSource]], the number of entries of map.[[MapData]]).
   b. Perform IncrementSource(map.[[VersionSource]]).
8. Return deleted.
```

- [[req:lib.reactivity.map.delete-absent]] `delete(k)` where `k` is not a key MUST return false and MUST NOT re-run any reaction.

### SvelteMap.prototype.clear ( ) {#sec-sveltemap-clear}

```algorithm
1. Let map be the this value.
2. Perform ? RequireInternalSlot(map, [[KeySources]]).
3. Perform ? CheckMutation(map.[[VersionSource]]).
4. If map.[[MapData]] has no entries, return undefined.
5. Perform ! Call(%Map.prototype.clear%, map).
6. Perform InternalSet(map.[[SizeSource]], 0).
7. For each source s of map.[[KeySources]], perform InternalSet(s, -1).
8. Perform IncrementSource(map.[[VersionSource]]).
9. Remove all entries from map.[[KeySources]].
10. Return undefined.
```

- [[req:lib.reactivity.map.write-one-change]] The writes that one call of `set`, `delete` or `clear` makes to the sources of the map MUST be one change for eager effects: an `$inspect` callback that depends on several of these sources is called once per call, after all of them have changed.
- [[req:lib.reactivity.map.clear-empty]] `clear()` on an empty map MUST NOT re-run any reaction.

### SvelteMap.prototype.getOrInsert ( key, value ) {#sec-sveltemap-getorinsert}

```algorithm
1. Let map be the this value.
2. If ? Call(%Map.prototype.has%, map, « key ») is false, perform ? Invoke(map, "set", « key, value »).
3. Return ? Invoke(map, "get", « key »).
```

### SvelteMap.prototype.getOrInsertComputed ( key, callbackfn ) {#sec-sveltemap-getorinsertcomputed}

```algorithm
1. Let map be the this value.
2. If IsCallable(callbackfn) is false, throw a TypeError exception.
3. If ? Call(%Map.prototype.has%, map, « key ») is false, then
   a. Perform ? RequireInternalSlot(map, [[KeySources]]).
   b. Perform ? CheckMutation(map.[[VersionSource]]).
   c. Let value be ? Call(callbackfn, undefined, « key »).
   d. Perform ? Invoke(map, "set", « key, value »).
4. Return ? Invoke(map, "get", « key »).
```

Like `getOrInsert`, the method performs no brand check when key is already a key of map: called with a `Map` that is not a `SvelteMap` as the this value, it returns the value of the key, and it throws a `TypeError` only when it would insert.

- [[req:lib.reactivity.map.getorinsert]] `getOrInsert(k, v)` MUST insert `v` when `k` is not a key, notifying like `set`, and MUST return the value of `k` after that; when `k` is a key it MUST NOT change the map.
- [[req:lib.reactivity.map.getorinsertcomputed]] `getOrInsertComputed(k, f)` MUST call `f(k)` once and insert its result when `k` is not a key, and MUST NOT call `f` when `k` is a key. When `k` is not a key and the call is not allowed to write ([[ref:sec-checkmutation]]), it MUST throw `state_unsafe_mutation` before calling `f`.
- [[req:lib.reactivity.map.getorinsertcomputed-callable]] `getOrInsertComputed(k, f)` MUST throw a `TypeError`, without changing the map, if `f` is not callable, also when `k` is a key.
- [[req:lib.reactivity.map.getorinsert-tracks]] `getOrInsert` and `getOrInsertComputed` MUST read the key like `get`: a reaction that called them re-runs when the value of the key changes.

The methods `getOrInsert` and `getOrInsertComputed` exist on `SvelteMap.prototype` whether or not the host's `Map.prototype` has them; on the server they exist only if the host's `Map.prototype` has them.
