---
id: sec-store-derived
title: derived
---

`derived(stores, fn, initialValue)` creates a readable store whose value is computed by fn from the values of one store or of an array of stores (its **dependencies**). The dependencies are subscribed only while the derived store itself has subscribers.

## derived ( stores, fn [ , initialValue ] ) {#sec-store-derived-function}

```algorithm
derived(stores, fn, initialValue)
1. Let single be true if ! IsArray(stores) is false, and false otherwise.
2. If single is true, let deps be « stores »; otherwise let deps be the List of ? Get(stores, ! ToString(k)) for each integer k from 0 to ? LengthOfArrayLike(stores) - 1, in order. If stores is an array with a hole (an index below its length that it does not have as a property), the behavior of the function and of the returned store is implementation-defined.
3. If ToBoolean(d) is false for some element d of deps, throw an Error exception.
4. Let auto be true if ? Get(fn, "length") < 2, and false otherwise.
5. Let start be a new function with parameters set and update whose steps are DerivedStart(deps, single, fn, auto, set, update).
6. Return readable(initialValue, start) ([[ref:sec-store-readable]]).
```

The comparison of step 4 uses the `length` property of fn: a callback declared with fewer than two parameters before the first parameter with a default value or a rest parameter is **automatic**: its return value becomes the value of the store. For example `(v, set = undefined) => ...` and `(v, ...rest) => ...` have length 1 and are automatic, although they declare a second parameter. Otherwise the callback sets the value itself through set and update, and its return value is a cleanup function.

### DerivedStart ( deps, single, fn, auto, set, update ) {#sec-derivedstart}

```algorithm
DerivedStart(deps, single, fn, auto, set, update)
1. Let started be false.
2. Let values be ! ArrayCreate(0).
3. Let pending be a new empty set of indices.
4. Let cleanup be a new function that does nothing.
5. Let sync be a new function with no parameters whose steps are:
   a. If pending is not empty, return undefined.
   b. Perform ? Call(cleanup, undefined).
   c. If single is true, let arg be ! Get(values, "0"); otherwise let arg be values.
   d. Let result be ? Call(fn, undefined, « arg, set, update »).
   e. If auto is true, perform ? Call(set, undefined, « result »).
   f. Else if IsCallable(result) is true, set cleanup to result.
   g. Else, set cleanup to a new function that does nothing.
   h. Return undefined.
6. Let unsubscribers be a new empty List.
7. For each element d of deps, with index i, do
   a. Let run be a new function with parameter value whose steps are:
      i. Perform ! CreateDataPropertyOrThrow(values, ! ToString(i), value).
      ii. Remove i from pending.
      iii. If started is true, perform ? Call(sync, undefined).
   b. Let invalidate be a new function whose steps are: add i to pending.
   c. Append ? SubscribeToStore(d, run, invalidate) ([[ref:sec-subscribetostore]]) to unsubscribers.
8. Set started to true.
9. Perform ? Call(sync, undefined).
10. Return a new function stop with no parameters whose steps are:
   a. For each element u of unsubscribers, in order, perform ? Call(u, undefined).
   b. Perform ? Call(cleanup, undefined).
   c. Set started to false.
```

The same Array object values is passed to every call of fn made during one started period of the store (when the dependencies are given as an array). Every callback, automatic or not, receives set and update as its second and third arguments.

The pending set makes `derived` **glitch-free** for dependencies that are invalidated together. A dependency that receives a new value first calls the invalidate callbacks of its subscribers (marking D's index pending), and only later, through the store notification queue ([[ref:sec-store-notification-queue]]), their run callbacks; D does not call fn while the index of any of its dependencies is pending. Step 5.a makes this check before step 5.b calls the cleanup function; if the cleanup function writes a dependency during a delivery, fn is called with the earlier value of that dependency, and again when the new value is delivered. Since pending is a set, one delivered value clears the index however many invalidations preceded it, so a dependency that is written again by a subscriber callback while its earlier notification is queued is passed to fn with the earlier value first ([[ref:lib.store.derived.reentrant-write]]).

Invalidations are not propagated through derived stores: a derived dependency invalidates D only when it writes its own new value. A dependency that depends on the written store through a longer path can therefore still be unmarked when the notification of another dependency is delivered; fn is then called with its old value, and again with the new one.

Because the store returned by `derived` is a `readable` store, its value is kept when it stops. When it starts again, its first subscriber receives the value it had when it stopped (or initialValue if it never had another one), unless fn sets a value synchronously.

- [[req:lib.store.derived.single]] When stores is not an array, fn MUST be called with the value of that store as its first argument.
- [[req:lib.store.derived.array]] When stores is an array, fn MUST be called with an array of the values of its elements, in order, as its first argument. An empty array MUST be accepted.
- [[req:lib.store.derived.auto]] When the `length` of fn is less than 2 (including a callback whose second parameter has a default value or is a rest parameter), the value returned by fn MUST become the value of the store (written with `set`, so subject to SafeNotEqual, [[ref:sec-safenotequal]]); fn MUST nevertheless receive set and update as its second and third arguments.
- [[req:lib.store.derived.manual]] When the `length` of fn is 2 or more, fn MUST receive `set` and `update` functions of the derived store, its return value MUST NOT become the value, and the value MUST be initialValue (undefined if absent) until set or update is called.
- [[req:lib.store.derived.cleanup]] When fn has two or more parameters and returns a function, that function MUST be called before the next call of fn and when the store stops; a return value that is not a function MUST be ignored.
- [[req:lib.store.derived.lazy]] A derived store MUST NOT subscribe to its dependencies before it has a subscriber, and MUST unsubscribe from all of them when its last subscriber unsubscribes; fn MUST be called for the first time after all dependencies have been subscribed.
- [[req:lib.store.derived.stopped]] After a derived store has stopped, a notification from a dependency that was already queued and is delivered later MUST NOT call fn. (When the cleanup function that step 5.b of [[ref:sec-derivedstart]] calls stops the store, the recomputation that called it has already begun: it goes on and calls fn, and a cleanup function that this call returns is never called.)
- [[req:lib.store.derived.glitch-free]] fn MUST NOT be called while the index of a dependency is pending (the dependency has been invalidated and has not delivered a value since), however many dependencies there are, except when the cleanup function that the same recomputation has just called (step 5.b of [[ref:sec-derivedstart]]) wrote that dependency. In particular, when a single `set` changes several dependencies that are each derived directly from the written store and from no other store that this `set` changes, and no callback writes a store except that the callback of a derived store sets that store at most once, fn MUST be called once, with the new values of all of them.
- [[req:lib.store.derived.reentrant-write]] pending is a set, so the first value that a dependency delivers clears its index, however many times it was invalidated before: when a subscriber of a dependency writes the dependency again while the notifications of an earlier write are still queued, fn MUST be called with the earlier value (although the dependency already holds the later one), and again with the later value when it is delivered. With `d = derived(a, fn)`, a subscriber of `a` subscribed before `d` that calls `a.set(2)` when it receives 1, and `a.set(1)`, fn is called with 1 and then with 2, and the subscribers of `d` receive 1 and then 2.
- [[req:lib.store.derived.unequal-paths]] When the notification of a dependency is delivered before another dependency, which depends on the same written store through a longer path, has been recomputed, fn MUST be called with the old value of the latter, and again when the latter delivers its new value: with `b` derived from `a` and without other subscribers, `derived([a, b], fn)` calls fn twice when `a` is set to a value that changes `b`. (With `derived([b, a], fn)`, or when `b` already had a subscriber, `b` is recomputed first and fn is called once.)
- [[req:lib.store.derived.restart]] When a derived store is started again after it stopped, its first subscriber MUST receive the last value the store had, unless fn sets another value synchronously.
- [[req:lib.store.derived.falsy]] `derived` MUST throw an `Error` when stores is falsy, or is an array that has an element that is falsy and not undefined (for example `null` or `0`).

When stores is an array that has a hole or an element that is undefined, the behavior of `derived` and of the store it returns is undefined: this document places no requirement on it, and the conformance suite does not test it ([[ref:sec-undefined-behavior]], [[ref:sec-annex-e-00-front-undefined]]).

> NOTE: The types of `derived` do not allow such an array. The reference implementation throws for an element that is undefined, and accepts a hole, after which the stop of the store throws a `TypeError` (since sveltejs/svelte#10969; Svelte 4 tolerated holes). A Svelte maintainer decided that both cases are undefined behavior.

> NOTE: The reference implementation records the pending dependencies in a 32-bit integer mask indexed by `1 << i`. For a derived store with more than 32 dependencies, indices that differ by a multiple of 32 share a bit, and fn can be called with a mix of old and new values, violating [[ref:lib.store.derived.glitch-free]]. The test `20-stdlib-reactivity/derived-diamond-many` is an expected failure of the reference implementation. The mask comes from the commit that introduced glitch-free stores (a2ff93cb7), whose purpose it defeats above 32 dependencies. sveltejs/svelte#18706 proposed a fix and was closed because stores are in maintenance mode, without disputing the defect; sveltejs/svelte#19273 proposes it again.

> NOTE: The reference implementation records the pending dependencies in a bit mask, set by an invalidation and cleared by a value, as Svelte 3 and 4 did, which gives [[ref:lib.store.derived.reentrant-write]]. Calling fn only once the last invalidation of each dependency is followed by a value would need a count per dependency; nothing in the documentation or the history of `svelte/store` asks for it, and it is specified as the reference behaves.

> NOTE: [[ref:lib.store.derived.unequal-paths]] is a known limitation (sveltejs/svelte#10376) that the maintainers decided to keep, as stores keep working as in Svelte 4 (sveltejs/svelte#10575, closed).
