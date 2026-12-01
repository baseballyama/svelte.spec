---
id: sec-store-derived
title: derived
---

`derived(stores, fn, initialValue)` creates a readable store whose value is computed by fn from the values of one store or of an array of stores (its **dependencies**). The dependencies are subscribed only while the derived store itself has subscribers.

## derived ( stores, fn [ , initialValue ] ) {#sec-store-derived-function}

```algorithm
derived(stores, fn, initialValue)
1. Let single be true if ! IsArray(stores) is false, and false otherwise.
2. If single is true, let deps be « stores »; otherwise let deps be the List of ? Get(stores, ! ToString(k)) for each integer k from 0 to ? LengthOfArrayLike(stores) - 1, in order (a hole of a sparse array gives undefined).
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

The pending set makes `derived` **glitch-free**: when a store A notifies a derived store D and other dependencies of D, D is recomputed once, with the new values of all its dependencies. A dependency that receives a new value first calls the invalidate callbacks of its subscribers (marking D's index pending), and only later, through the store notification queue ([[ref:sec-store-notification-queue]]), their run callbacks; D does not call fn while any of its dependencies has an invalidation that has not yet been followed by a value.

Because the store returned by `derived` is a `readable` store, its value is kept when it stops. When it starts again, its first subscriber receives the value it had when it stopped (or initialValue if it never had another one), unless fn sets a value synchronously.

- [[req:lib.store.derived.single]] When stores is not an array, fn MUST be called with the value of that store as its first argument.
- [[req:lib.store.derived.array]] When stores is an array, fn MUST be called with an array of the values of its elements, in order, as its first argument. An empty array MUST be accepted.
- [[req:lib.store.derived.auto]] When the `length` of fn is less than 2 (including a callback whose second parameter has a default value or is a rest parameter), the value returned by fn MUST become the value of the store (written with `set`, so subject to SafeNotEqual, [[ref:sec-safenotequal]]); fn MUST nevertheless receive set and update as its second and third arguments.
- [[req:lib.store.derived.manual]] When the `length` of fn is 2 or more, fn MUST receive `set` and `update` functions of the derived store, its return value MUST NOT become the value, and the value MUST be initialValue (undefined if absent) until set or update is called.
- [[req:lib.store.derived.cleanup]] When fn has two or more parameters and returns a function, that function MUST be called before the next call of fn and when the store stops; a return value that is not a function MUST be ignored.
- [[req:lib.store.derived.lazy]] A derived store MUST NOT subscribe to its dependencies before it has a subscriber, and MUST unsubscribe from all of them when its last subscriber unsubscribes; fn MUST be called for the first time after all dependencies have been subscribed.
- [[req:lib.store.derived.stopped]] After a derived store has stopped, a notification from a dependency that was already queued MUST NOT call fn.
- [[req:lib.store.derived.glitch-free]] When a single `set` changes several dependencies of a derived store, directly or through other derived stores, fn MUST be called once, with the new values of all of them; it MUST NOT be called with a mix of old and new values.
- [[req:lib.store.derived.restart]] When a derived store is started again after it stopped, its first subscriber MUST receive the last value the store had, unless fn sets another value synchronously.
- [[req:lib.store.derived.falsy]] `derived` MUST throw an `Error` when stores is falsy or is an array that has a falsy element. A hole of a sparse array counts as the element undefined.

> NOTE: The reference implementation checks the elements with `Array.prototype.every` and subscribes with `Array.prototype.map`, which both skip holes. `derived([, a], fn)` therefore does not throw; the store calls fn with a values array that has a hole, and the stop of the store throws a `TypeError` because its list of unsubscribers has a hole. The test `20-stdlib-reactivity/derived-sparse-array` is a proposed expected failure of the reference implementation.

> NOTE: The reference implementation records the pending dependencies in a 32-bit integer mask indexed by `1 << i`. For a derived store with more than 32 dependencies, indices that differ by a multiple of 32 share a bit, and fn can be called with a mix of old and new values, violating [[ref:lib.store.derived.glitch-free]]. The test `20-stdlib-reactivity/derived-diamond-many` is a proposed expected failure of the reference implementation.
