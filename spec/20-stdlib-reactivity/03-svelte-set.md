---
id: sec-svelteset
title: SvelteSet
---

`SvelteSet` is a subclass of `Set` ([ECMA-262 Set objects](https://tc39.es/ecma262/#sec-set-objects)). In the client variant, an instance has the internal slot of a `Set` ([[SetData]]) and the following ones:

| Slot | Value |
|---|---|
| [[ValueSources]] | a mapping from values (compared with SameValueZero) to sources: the **value sources**. Every key of [[ValueSources]] is an element of [[SetData]]. |
| [[VersionSource]] | a source holding a counter: written whenever an element is added or removed |
| [[SizeSource]] | a source holding the number of elements |
| [[CreationRun]] | the creation run of the instance ([[ref:sec-stdlib-reactivity-creation-run]]) |

In the server variant, `SvelteSet` behaves as `Set` ([[ref:lib.reactivity.variants.server-builtins]]).

## SvelteSet ( [ iterable ] ) {#sec-svelteset-constructor}

```algorithm
SvelteSet(iterable)
1. If NewTarget is undefined, throw a TypeError exception.
2. Let set be ? OrdinaryCreateFromConstructor(NewTarget, "%SvelteSet.prototype%", « [[SetData]], [[ValueSources]], [[VersionSource]], [[SizeSource]], [[CreationRun]] »).
3. Set set.[[SetData]] to a new empty List.
4. Set set.[[ValueSources]] to a new empty mapping.
5. Set set.[[VersionSource]] to CreateSource(0).
6. Set set.[[SizeSource]] to CreateSource(0).
7. Set set.[[CreationRun]] to the current run.
8. In development mode, set iterable to ? Construct(%Set%, « iterable »).
9. If ToBoolean(iterable) is true, then
   a. For each value next produced by iterating iterable with ? GetIterator(iterable, sync), perform ! Call(%Set.prototype.add%, set, « next »).
   b. Set set.[[SizeSource]].[[Value]] to the number of elements of set.[[SetData]].
10. Return set.
```

- [[req:lib.reactivity.set.constructor]] `new SvelteSet(iterable)` MUST create a set with the distinct elements of iterable in order of first occurrence; with no argument, `undefined` or `null` it MUST create an empty set; a truthy non-iterable argument MUST throw a `TypeError`, and in development mode the constructor MUST throw whenever `new Set(iterable)` throws, with the same exception (a `TypeError` for an argument that is not iterable, or the value that the iterator of the argument throws).
- [[req:lib.reactivity.set.constructor-unvalidated]] In production mode, the client variant MUST create an empty set when iterable is falsy (including `0`, `false`, `NaN` and `0n`).

> NOTE: Step 8 validates the argument with the native constructor, whose exception propagates. The validation is performed only in development mode by design: the reference implementation has the comment "If the value is invalid then the native exception will fire here" on a development-only construction (sveltejs/svelte#10781, commit 3f7fcf9ae; sveltejs/svelte#14103, commit 9883e7078). The server variant is the native `Set` and always validates.

## Reading {#sec-svelteset-reading}

### SvelteSet.prototype.has ( value ) {#sec-svelteset-has}

```algorithm
1. Let set be the this value.
2. Perform ? RequireInternalSlot(set, [[ValueSources]]).
3. Let has be ! Call(%Set.prototype.has%, set, « value »).
4. Let s be the entry of set.[[ValueSources]] for value, or empty if there is none.
5. If s is empty, then
   a. If has is false, then
      i. Perform Get(set.[[VersionSource]]).
      ii. Return false.
   b. Set s to CreateInstanceSource(set, true).
   c. Add value → s to set.[[ValueSources]].
6. Perform Get(s).
7. Return has.
```

- [[req:lib.reactivity.set.has-present]] A reaction that called `has(v)` while `v` was an element MUST re-run when `v` is deleted and when the set is cleared, and MUST NOT re-run when other elements are added or deleted.
- [[req:lib.reactivity.set.has-absent]] A reaction that called `has(v)` while `v` was not an element MUST re-run when an element is added.

### SvelteSet.prototype.values ( ) {#sec-svelteset-values}

```algorithm
1. Let set be the this value.
2. Perform ? RequireInternalSlot(set, [[ValueSources]]).
3. Perform Get(set.[[VersionSource]]).
4. Return ! Call(%Set.prototype.values%, set).
```

### SvelteSet.prototype.keys ( ) {#sec-svelteset-keys}

```algorithm
1. Let set be the this value.
2. Return ? Invoke(set, "values").
```

### SvelteSet.prototype.entries ( ) {#sec-svelteset-entries}

```algorithm
1. Let set be the this value.
2. Perform ? RequireInternalSlot(set, [[ValueSources]]).
3. Perform Get(set.[[VersionSource]]).
4. Return ! Call(%Set.prototype.entries%, set).
```

### SvelteSet.prototype [ @@iterator ] ( ) {#sec-svelteset-iterator}

```algorithm
1. Let set be the this value.
2. Return ? Invoke(set, "keys").
```

### get SvelteSet.prototype.size {#sec-svelteset-size}

```algorithm
1. Let set be the this value.
2. Perform ? RequireInternalSlot(set, [[ValueSources]]).
3. Return Get(set.[[SizeSource]]).
```

### Methods that read the whole set {#sec-svelteset-read-methods}

The methods of this clause are installed on `SvelteSet.prototype` by the first call of the `SvelteSet` constructor ([[ref:sec-svelteset-lazy-methods]]). Once a `SvelteSet` has been constructed, for each name *m* of « `forEach`, `isDisjointFrom`, `isSubsetOf`, `isSupersetOf` », `SvelteSet.prototype[m]` is a function that performs the following steps when called with arguments *args*:

```algorithm
1. Let set be the this value.
2. Perform ? RequireInternalSlot(set, [[ValueSources]]).
3. Perform Get(set.[[VersionSource]]).
4. Return ? Call(%Set.prototype%[m], set, args).
```

Once a `SvelteSet` has been constructed, for each name *m* of « `difference`, `intersection`, `symmetricDifference`, `union` », `SvelteSet.prototype[m]` is a function that performs the following steps when called with arguments *args*:

```algorithm
1. Let set be the this value.
2. Perform ? RequireInternalSlot(set, [[ValueSources]]).
3. Perform Get(set.[[VersionSource]]).
4. Let result be ? Call(%Set.prototype%[m], set, args).
5. Return ? Construct(%SvelteSet%, « result »).
```

The built-in methods access the argument through its `size`, `has` and `keys` properties ([GetSetRecord](https://tc39.es/ecma262/#sec-getsetrecord)); when the argument is itself a `SvelteSet`, those reads are reactive reads of the argument. If the host's `Set.prototype` has no method named *m*, calling `SvelteSet.prototype[m]` throws a `TypeError`.

- [[req:lib.reactivity.set.iterate]] A reaction that called `values()`, `keys()`, `entries()`, `forEach(...)` or iterated the set MUST re-run when an element is added or deleted and when a non-empty set is cleared.
- [[req:lib.reactivity.set.size]] A reaction that read `size` MUST re-run when the number of elements changes.
- [[req:lib.reactivity.set.set-methods]] A reaction that called `isDisjointFrom`, `isSubsetOf` or `isSupersetOf` on a `SvelteSet` MUST re-run when an element of that set is added or deleted.
- [[req:lib.reactivity.set.set-like-result]] `difference`, `intersection`, `symmetricDifference` and `union` called on a `SvelteSet` MUST return a new `SvelteSet` with the elements of the built-in result, and a reaction that called them MUST re-run when an element of the receiver is added or deleted.

## Writing {#sec-svelteset-writing}

### SvelteSet.prototype.add ( value ) {#sec-svelteset-add}

```algorithm
1. Let set be the this value.
2. Perform ? RequireInternalSlot(set, [[ValueSources]]).
3. Perform ? CheckMutation(set.[[VersionSource]]).
4. If ! Call(%Set.prototype.has%, set, « value ») is false, then
   a. Perform ! Call(%Set.prototype.add%, set, « value »).
   b. Perform InternalSet(set.[[SizeSource]], the number of elements of set.[[SetData]]).
   c. Perform IncrementSource(set.[[VersionSource]]).
5. Return set.
```

- [[req:lib.reactivity.set.add-present]] `add(v)` where `v` is already an element MUST NOT re-run any reaction, and MUST return the set.

### SvelteSet.prototype.delete ( value ) {#sec-svelteset-delete}

```algorithm
1. Let set be the this value.
2. Perform ? RequireInternalSlot(set, [[ValueSources]]).
3. Let s be the entry of set.[[ValueSources]] for value, or empty if there is none.
4. Perform ? CheckMutation(set.[[VersionSource]]).
5. Let deleted be ! Call(%Set.prototype.delete%, set, « value »).
6. If s is not empty, then
   a. Remove the entry for value from set.[[ValueSources]].
   b. Perform InternalSet(s, false).
7. If deleted is true, then
   a. Perform InternalSet(set.[[SizeSource]], the number of elements of set.[[SetData]]).
   b. Perform IncrementSource(set.[[VersionSource]]).
8. Return deleted.
```

### SvelteSet.prototype.clear ( ) {#sec-svelteset-clear}

```algorithm
1. Let set be the this value.
2. Perform ? RequireInternalSlot(set, [[ValueSources]]).
3. Perform ? CheckMutation(set.[[VersionSource]]).
4. If set.[[SetData]] has no elements, return undefined.
5. Perform ! Call(%Set.prototype.clear%, set).
6. For each source s of set.[[ValueSources]], perform InternalSet(s, false).
7. Remove all entries from set.[[ValueSources]].
8. Perform InternalSet(set.[[SizeSource]], 0).
9. Perform IncrementSource(set.[[VersionSource]]).
10. Return undefined.
```

- [[req:lib.reactivity.set.delete-absent]] `delete(v)` where `v` is not an element MUST return false and MUST NOT re-run any reaction; `clear()` of an empty set MUST NOT re-run any reaction.

The other members of `Set.prototype` are inherited unchanged; `SvelteSet.prototype` defines no other methods.

## Installation of the whole-set methods {#sec-svelteset-lazy-methods}

Whether the methods of [[ref:sec-svelteset-read-methods]] are own properties of `SvelteSet.prototype` before the first `SvelteSet` is constructed is implementation-defined. Before then, `SvelteSet.prototype.forEach` and the other names may resolve to the inherited methods of `Set.prototype`, which do not read [[VersionSource]] and do not return a `SvelteSet`. Because these methods can only be called with a `SvelteSet` as the this value once a `SvelteSet` exists, the difference is observable only through the properties of `SvelteSet.prototype` themselves, or by calling them on an object that was created with `SvelteSet.prototype` as its prototype without running the constructor.

- [[req:lib.reactivity.set.methods-installed]] In the client variant, after a `SvelteSet` has been constructed, `SvelteSet.prototype` MUST have own properties `forEach`, `isDisjointFrom`, `isSubsetOf`, `isSupersetOf`, `difference`, `intersection`, `symmetricDifference` and `union`, which are not the methods of `Set.prototype`. They exist even when the host's `Set.prototype` lacks a method of that name ([[ref:sec-svelteset-read-methods]]).
