---
id: sec-store-writable-readable
title: writable and readable
---

## writable ( value [ , start ] ) {#sec-store-writable}

```algorithm
writable(value, start)
1. If start is undefined, set start to a new function that does nothing and returns undefined.
2. Let S be a new store record { [[Value]]: value, [[Start]]: start, [[Stop]]: null, [[Subscribers]]: a new empty List }.
3. Let setFn be a new built-in function with parameter newValue whose steps are:
   a. Perform ? StoreSet(S, newValue).
   b. Return undefined.
4. Let updateFn be a new built-in function with parameter fn whose steps are:
   a. Let newValue be ? Call(fn, undefined, « S.[[Value]] »).
   b. Perform ? StoreSet(S, newValue).
   c. Return undefined.
5. Let subscribeFn be a new built-in function with parameters run and invalidate whose steps are:
   a. Return ? StoreSubscribe(S, run, invalidate, setFn, updateFn).
6. Let O be OrdinaryObjectCreate(%Object.prototype%).
7. Perform ! CreateDataPropertyOrThrow(O, "set", setFn).
8. Perform ! CreateDataPropertyOrThrow(O, "update", updateFn).
9. Perform ! CreateDataPropertyOrThrow(O, "subscribe", subscribeFn).
10. Return O.
```

The functions `set`, `update` and `subscribe` do not use their `this` value; they may be called detached from O.

### StoreSubscribe ( S, run, invalidate, setFn, updateFn ) {#sec-storesubscribe}

```algorithm
StoreSubscribe(S, run, invalidate, setFn, updateFn)
1. If invalidate is undefined, set invalidate to a new function that does nothing.
2. Let sub be a new subscriber record { [[Run]]: run, [[Invalidate]]: invalidate }.
3. Append sub to S.[[Subscribers]].
4. If S.[[Subscribers]] has exactly one element, then
   a. Let result be ? Call(S.[[Start]], undefined, « setFn, updateFn »).
   b. If ToBoolean(result) is true, set S.[[Stop]] to result; otherwise set S.[[Stop]] to a new function that does nothing.
5. Perform ? Call(run, undefined, « S.[[Value]] »).
6. Return a new built-in function unsubscribe with no parameters whose steps are:
   a. If sub is an element of S.[[Subscribers]], remove it.
   b. If S.[[Subscribers]] is empty and S.[[Stop]] is not null, then
      i. Perform ? Call(S.[[Stop]], undefined).
      ii. Set S.[[Stop]] to null.
   c. Return undefined.
```

While [[Start]] runs (step 4.a), the store is not yet started, so a `set` made synchronously by start changes [[Value]] without notifying anyone; the first subscriber then receives the latest value in step 5.

A store is **started** while its [[Stop]] is not null. Step 6.b.ii sets [[Stop]] to null only after the stop function returned. A store is **stopping** from the start of the call of step 6.b.i until step 6.b.ii or, if that call throws (also because [[Stop]] is not callable), until the next time its start function returns. The steps above decide the cases in which the store is used while it is stopping:

- a `set` made by the start function notifies the subscribers, and an unsubscriber that leaves the store without subscribers calls the stop function again;
- when a stop function that returns normally has subscribed to its own store, the store has subscribers but is not started afterwards: `set` changes [[Value]] without notifying them, and the stop function of the last start is never called. The store is started again when the number of its subscribers next goes from zero to one.

If start throws, sub stays subscribed and the store is never started; the behavior of such a store is implementation-defined.

### StoreSet ( S, newValue ) {#sec-storeset}

```algorithm
StoreSet(S, newValue)
1. If SafeNotEqual(S.[[Value]], newValue) is false, return unused.
2. Set S.[[Value]] to newValue.
3. If S.[[Stop]] is null, return unused.
4. Let queue be the store notification queue ([[ref:sec-store-notification-queue]]).
5. Let deliver be true if queue is empty, and false otherwise.
6. For each subscriber record sub of S.[[Subscribers]], in order, visiting the records appended to S.[[Subscribers]] while this step runs and not visiting the records removed from it before they are visited, do
   a. Perform ? Call(sub.[[Invalidate]], undefined).
   b. Append the pair (sub, S.[[Value]]) to queue.
7. If deliver is true, then
   a. Let i be 0.
   b. Repeat, while i is less than the number of elements of queue,
      i. Let (sub, v) be the element of queue at index i.
      ii. Perform ? Call(sub.[[Run]], undefined, « v »).
      iii. Set i to i + 1.
   c. Remove all elements from queue.
8. Return unused.
```

Step 6 iterates S.[[Subscribers]] the way `Set.prototype.forEach` iterates a set ([ECMA-262](https://tc39.es/ecma262/#sec-set.prototype.foreach)). Consequently, when an invalidate callback unsubscribes a subscriber that has not been visited yet, that subscriber is not notified; when an invalidate callback subscribes a new subscriber, its `subscribe` call delivers the new value ([[ref:sec-storesubscribe]] step 5), and step 6 then also visits it, so its run callback is called a second time with the same value.

Step 6 calls the invalidate callbacks of all subscribers before step 7 calls any run callback. `derived` uses the invalidate callback to postpone its recomputation until all of its dependencies have delivered their new values ([[ref:sec-store-derived]]).

- [[req:lib.store.writable.shape]] `writable(value, start)` MUST return an object with the own enumerable data properties `set`, `update` and `subscribe`, which are functions.
- [[req:lib.store.writable.initial]] `subscribe(run)` MUST call run synchronously with the current value before it returns, and MUST return a function (the unsubscriber). It makes this call once; the new subscriber is already subscribed when it is made, so a `set` made by the call notifies the new subscriber as well, as [[ref:lib.store.writable.set]] states. For example, if the store is started when the call is made, and `subscribe` is called neither during a delivery nor by an invalidate callback, a run callback that calls `set(1)` when it receives 0 is called with 0 and then with 1 before `subscribe` returns.
- [[req:lib.store.writable.set]] If SafeNotEqual(old value, v) is false, `set(v)` MUST have no effect (so `-0` does not replace `0`). Otherwise it MUST store v and, if the store is started ([[ref:sec-storesubscribe]]), MUST call every subscriber's run callback with v before `set` returns, with these exceptions: when the store notification queue is not empty, that is, when `set` is called during a delivery or by an invalidate callback after a notification was enqueued, the calls are made later, before the outermost `set` returns ([[ref:lib.store.queue.reentrant]]); a subscriber that an invalidate callback unsubscribes may not be called ([[ref:lib.store.writable.invalidate-unsubscribe]]); and when an invalidate callback sets the store again, the value delivered to the subscribers from that one on is the later value ([[ref:lib.store.writable.invalidate-set]]).
- [[req:lib.store.writable.order]] Subscribers MUST be notified in the order in which they subscribed; a function subscribed several times MUST be called once per subscription.
- [[req:lib.store.writable.invalidate]] `subscribe` MUST accept an optional second argument, an invalidate callback; `set` MUST call the invalidate callback of each subscriber that it notifies, with no arguments, before it makes the first run call of its delivery (step 7 of [[ref:sec-storeset]]). Which subscribers are notified when an invalidate callback changes the subscribers is stated by [[ref:lib.store.writable.invalidate-unsubscribe]] and [[ref:lib.store.writable.invalidate-subscribe]]; the run call that `subscribe` makes itself is not part of the delivery.
- [[req:lib.store.writable.idle-set]] `set` and `update` on a store without subscribers MUST store the new value, if SafeNotEqual(old value, new value) is true, without calling start; the next subscriber receives the value that the store then has, unless start sets another one ([[ref:lib.store.writable.start-set]]).
- [[req:lib.store.writable.update]] `update(fn)` MUST call fn with the current value as its only argument and then behave as `set` with the result.
- [[req:lib.store.writable.start]] start MUST be called with the arguments `set` and `update` exactly when the number of subscribers goes from zero to one, before the run callback of that subscriber is called.
- [[req:lib.store.writable.start-set]] Unless the store is stopping ([[ref:sec-storesubscribe]]), values passed to `set` synchronously by start MUST NOT be delivered as notifications; the first call of the first subscriber's run callback MUST have the last value set, and there is no other call unless the store is set again after start returned ([[ref:lib.store.writable.initial]]) or the subscriber was subscribed by an invalidate callback of the store ([[ref:lib.store.writable.invalidate-subscribe]]).
- [[req:lib.store.writable.stop]] When the number of subscribers of a started store that is not stopping ([[ref:sec-storesubscribe]]) goes from one to zero, the function returned by start (if any) MUST be called, once unless it calls an unsubscriber of the store itself; a later subscription MUST call start again.
- [[req:lib.store.writable.stop-result]] A falsy return value of start MUST be ignored. A truthy return value that is not callable MUST make the call of the last unsubscriber throw a `TypeError`.
- [[req:lib.store.writable.invalidate-unsubscribe]] When an invalidate callback called by `set` unsubscribes a subscriber that `set` has not yet invalidated, that subscriber MUST NOT be notified of the value.
- [[req:lib.store.writable.invalidate-subscribe]] When an invalidate callback called by `set` subscribes a new subscriber, that subscriber's run callback MUST be called with the new value by its own `subscribe`, and MUST be called with it a second time when the notifications of `set` are delivered, unless it is unsubscribed before `set` invalidates it ([[ref:lib.store.writable.invalidate-unsubscribe]]) or the store is set again before that ([[ref:lib.store.writable.invalidate-set]]).
- [[req:lib.store.writable.invalidate-set]] When an invalidate callback called by `set` sets the store to another value, the nested `set` MUST be performed completely as [[ref:sec-storeset]] states, and the outer `set` MUST then deliver the later value, not the value it was called with, to the subscriber whose invalidate callback it was and to the subscribers after it (step 6.b reads the current value).
- [[req:lib.store.writable.unsubscribe-idempotent]] Calling an unsubscriber more than once MUST have no effect after the first call; in particular it MUST NOT call the stop function again, unless the store is stopping ([[ref:sec-storesubscribe]]).

## readable ( value [ , start ] ) {#sec-store-readable}

```algorithm
readable(value, start)
1. Let w be writable(value, start).
2. Let O be OrdinaryObjectCreate(%Object.prototype%).
3. Perform ! CreateDataPropertyOrThrow(O, "subscribe", ! Get(w, "subscribe")).
4. Return O.
```

- [[req:lib.store.readable]] `readable(value, start)` MUST return an object whose only own property is `subscribe`, which behaves as the `subscribe` of `writable(value, start)`; start receives `set` and `update` functions of that writable store.
