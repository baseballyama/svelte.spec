---
id: sec-store-bridges
title: toStore and fromStore
---

`toStore` turns a reactive getter (and optionally a setter) into a store, and `fromStore` turns a store into an object whose property `current` is a reactive read. They let code written with runes interoperate with code written for stores.

## toStore ( get [ , set ] ) {#sec-store-tostore}

In the client variant:

```algorithm
toStore(get, set)
1. Let effect be ActiveEffect and reaction be ActiveReaction.
2. Let initialValue be ? Call(get, undefined).
3. Let start be a new function with parameter storeSet whose steps are:
   a. Let ran be the negation of IsStrictlyEqual(S.[[Value]], ? Call(get, undefined)), where S is the store record of the store created by step 4.
   b. Let savedReaction be ActiveReaction and savedEffect be ActiveEffect.
   c. Set ActiveReaction to reaction and ActiveEffect to effect.
   d. Let root be CreateEffect(root, rootFn) ([[ref:sec-createeffect]]), where rootFn is a new function whose steps are:
      i. Perform ? CreateEffect(render, renderFn), where renderFn is a new function whose steps are:
         1. Let value be ? Call(get, undefined).
         2. If ran is true, perform ? Call(storeSet, undefined, « value »).
   e. Set ActiveReaction to savedReaction and ActiveEffect to savedEffect. (This step is performed even if step d threw.)
   f. ReturnIfAbrupt(root).
   g. Set ran to true.
   h. Return a new function that performs DestroyEffect(root) ([[ref:sec-destroyeffect]]).
4. Let store be writable(initialValue, start) ([[ref:sec-store-writable]]).
5. Let O be OrdinaryObjectCreate(%Object.prototype%).
6. If ToBoolean(set) is true, then
   a. Perform ! CreateDataPropertyOrThrow(O, "set", set).
   b. Perform ! CreateDataPropertyOrThrow(O, "update", updateFn), where updateFn is a new function with parameter fn whose steps are:
      i. Return ? Call(set, undefined, « ? Call(fn, undefined, « ? Call(get, undefined) ») »).
7. Perform ! CreateDataPropertyOrThrow(O, "subscribe", ! Get(store, "subscribe")).
8. Return O.
```

The render effect runs get once synchronously when the store starts, which records its dependencies; it runs again, and writes the store, whenever those dependencies change and effects are flushed ([[ref:sec-flush]]). A change of get's value is therefore delivered to subscribers when effects are flushed, not synchronously. The effect root is created as a child of the effect that was active when `toStore` was called, so it is traversed with that effect while that effect exists. It is not destroyed with it: when that effect is destroyed or re-runs, the root becomes an independent root ([[ref:sec-reactivity-effect-kinds]]), and get keeps running, and the subscribers keep being notified, until the last subscriber unsubscribes.

> NOTE: The reference implementation compares get's value with initialValue, the value get returned when `toStore` was called, in step 3.a, instead of with the store's current value. On the first start the two are the same. When the store is started again after a period in which it delivered other values, and get's value is then IsStrictlyEqual to initialValue again, the reference does not write the store, and the new first subscriber receives the stale value of the previous period. This violates [[ref:lib.store.tostore.initial]]. The test `20-stdlib-reactivity/tostore-restart` is an expected failure of the reference implementation. The comparison was added by sveltejs/svelte#14015 (commit 435a9c1cd, "ensure toStore subscription correctly syncs latest value", for sveltejs/svelte#14010), which covered only the first start; its code comment states the intent to detect a value that has changed before `subscribe` is called. sveltejs/svelte#19459 proposes a fix.

When the store is started, or started again, after the effect that was active when `toStore` was called has been destroyed, step 3.c makes that destroyed effect the active effect, so the new root is appended to its children (step 6 of [[ref:sec-createeffect]]), where no traversal reaches it. Whether changes of the signals read by get are then delivered to the subscribers is implementation-defined (Annex E); [[ref:lib.store.tostore.update]] applies to stores started while that effect is not destroyed. The reference does not deliver them: it makes the captured effect active in the same way.

The call of get in step 2 is made in the current context: if `toStore` is called while a reaction runs, the signals that get reads become dependencies of that reaction.

In the server variant:

```algorithm
toStore(get, set)
1. Let store be writable(? Call(get, undefined)).
2. Perform steps 5 to 8 of the client variant.
```

On the server the store's value is the value of get when `toStore` was called; calling `set` or `update` calls the set argument but does not change the store's value.

- [[req:lib.store.tostore.readable]] `toStore(get)` without a truthy set argument MUST return an object whose only own property is `subscribe`.
- [[req:lib.store.tostore.initial]] In the client variant, the first subscriber MUST receive the value of get at the time it subscribes, even if that value changed after `toStore` was called. This holds each time the store is started, including after its last subscriber unsubscribed and a new subscriber subscribes.
- [[req:lib.store.tostore.outlives-parent]] In the client variant, destroying the effect that was active when `toStore` was called MUST NOT stop a store that still has subscribers: later changes of the signals read by get MUST still be delivered when effects are flushed.
- [[req:lib.store.tostore.update]] In the client variant, while the store has subscribers and was started while the effect that was active when `toStore` was called was not destroyed (or with no such effect), a change of the signals read by get MUST make get run again when effects are flushed, once for all the changes made before the flush, and MUST notify the subscribers with the new value of get if SafeNotEqual(the value of the store, the new value) is true (step 1 of [[ref:sec-storeset]]): when get yields the same primitive value as before, no subscriber is notified. A change that is made during the flush, for example by a subscriber that writes a signal that get reads, makes get run again in the same flush (step 4 of [[ref:sec-flush]]). After the last subscriber unsubscribed, get MUST no longer be run.
- [[req:lib.store.tostore.writable]] `toStore(get, set)` MUST return an object with own properties `set`, `update` and `subscribe`; `set` MUST be the set argument, and `update(fn)` MUST call set with the result of calling fn with the result of get.
- [[req:lib.store.tostore.server]] In the server variant, the value delivered to subscribers MUST be the value get returned when `toStore` was called; `set` and `update` MUST call the set argument.

## fromStore ( store ) {#sec-store-fromstore}

In the client variant:

```algorithm
fromStore(store)
1. Let value be undefined.
2. Let start be a new function with parameter update whose steps are:
   a. Let ran be false.
   b. Let run be a new function with parameter v whose steps are:
      i. Set value to v.
      ii. If ran is true, perform ? Call(update, undefined).
   c. Let unsubscribe be ? Invoke(store, "subscribe", « run »).
   d. Set ran to true.
   e. Return unsubscribe.
3. Let subscribe be createSubscriber(start) ([[ref:sec-createsubscriber-function]]).
4. Let current be a new function with no parameters whose steps are:
   a. If IsTrackingContext() is true ([[ref:sec-istrackingcontext]]), then
      i. Perform ? Call(subscribe, undefined).
      ii. Return value.
   b. Return ? get(store) ([[ref:sec-store-get]]).
5. Return FromStoreObject(store, current).
```

### FromStoreObject ( store, current ) {#sec-fromstoreobject}

```algorithm
FromStoreObject(store, current)
1. Let O be OrdinaryObjectCreate(%Object.prototype%).
2. If ? HasProperty(store, "set") is true, let setter be a new function with parameter v whose steps are: perform ? Invoke(store, "set", « v »); otherwise let setter be undefined.
3. Perform ! DefinePropertyOrThrow(O, "current", PropertyDescriptor { [[Get]]: current, [[Set]]: setter, [[Enumerable]]: true, [[Configurable]]: true }).
4. Return O.
```

While an effect depends on `current`, directly or through deriveds, the store is subscribed once, through createSubscriber ([[ref:sec-createsubscriber]]); every value the store delivers after the subscription was made re-runs those reactions. When no reaction depends on `current` any longer, the store is unsubscribed. Outside a reaction, each read of `current` subscribes to the store and unsubscribes again.

Because start calls the result of `subscribe` as the stop function of createSubscriber, `fromStore` requires a store whose `subscribe` returns a function; with a store whose `subscribe` returns an object with an `unsubscribe` method, the behavior when the last reaction stops depending on `current` is implementation-defined (the reference implementation throws a `TypeError` from a microtask).

In the server variant, `fromStore(store)` returns FromStoreObject(store, current), where current is a new function whose steps are: return ? get(store).

- [[req:lib.store.fromstore.untracked]] Reading `current` while IsTrackingContext() is false MUST return `get(store)`, subscribing to the store and unsubscribing again.
- [[req:lib.store.fromstore.reactive]] A reaction that read `current` MUST re-run when the store delivers a new value; the store MUST stay subscribed while an effect depends on `current`, directly or through deriveds, and MUST be unsubscribed when no reaction depends on `current` any longer ([[ref:lib.reactivity.subscriber.stop]]). While only deriveds on which no effect depends have read `current`, it is implementation-defined when the subscription ends (Annex E), but a later read of such a derived MUST yield a value computed from the current value of the store.
- [[req:lib.store.fromstore.setter]] If store has a property `set`, assigning to `current` MUST call `store.set` with the assigned value; otherwise `current` MUST be an accessor property without a setter.
- [[req:lib.store.fromstore.server]] In the server variant, every read of `current` MUST return `get(store)`.
