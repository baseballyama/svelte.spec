---
id: sec-svelte-store
title: The svelte/store module
---

The module `svelte/store` provides implementations of the store contract ([[ref:sec-store-contract]]) and bridges between stores and the reactivity model of [[ref:sec-reactivity]]. It exports the following bindings:

| Export | Clause |
|---|---|
| `writable` | [[ref:sec-store-writable]] |
| `readable` | [[ref:sec-store-readable]] |
| `derived` | [[ref:sec-store-derived]] |
| `readonly` | [[ref:sec-store-readonly]] |
| `get` | [[ref:sec-store-get]] |
| `toStore` | [[ref:sec-store-tostore]] |
| `fromStore` | [[ref:sec-store-fromstore]] |

- [[req:lib.store.exports]] The module `svelte/store` MUST export the functions `writable`, `readable`, `derived`, `readonly`, `get`, `toStore` and `fromStore`, in both variants ([[ref:sec-stdlib-reactivity-variants]]).

Only `toStore` and `fromStore` differ between the client and the server variant. The other functions do not use the reactivity model, except that they subscribe to stores inside Untrack ([[ref:sec-subscribetostore]]).

## Store records {#sec-store-records}

A store created by `writable` (and therefore by `readable` and `derived`) has an internal **store record** with the following fields:

| Field | Value |
|---|---|
| [[Value]] | the current value |
| [[Start]] | the start function given to `writable` |
| [[Stop]] | null while the store has no subscribers; otherwise the value returned by [[Start]] if it is truthy, or a function that does nothing |
| [[Subscribers]] | a List of subscriber records, in the order they subscribed |

A **subscriber record** has the fields [[Run]] and [[Invalidate]] (functions). Each call of `subscribe` creates a new subscriber record, even if the same function is passed more than once.

The store is **started** while [[Stop]] is not null.

## The store notification queue {#sec-store-notification-queue}

All stores created by `writable`, `readable` and `derived` share one **store notification queue**: a List of pairs (subscriber record, value), initially empty. A write to a store enqueues one notification per subscriber; the outermost write then delivers the queued notifications in order, including notifications enqueued while it is delivering them. Consequently a subscriber callback that writes to a store does not see its notifications delivered synchronously inside that write: they are delivered after every notification that was already queued.

Whether stores created by different copies of the implementation (for example the client and the server variant loaded in the same realm) share a queue is implementation-defined.

- [[req:lib.store.queue.reentrant]] When `set` is called while notifications are being delivered, the notifications it enqueues MUST be delivered after all notifications that were already queued, in the order they were enqueued, before the outermost `set` returns.
- [[req:lib.store.queue.snapshot]] Changes of the subscribers made while the notifications are delivered (by run callbacks) MUST NOT change the subscribers notified by a `set`: a subscriber that unsubscribes during the delivery still receives the notification that was already queued for it, and a subscriber that subscribes during the delivery receives only the call of its own `subscribe`. (Changes made by invalidate callbacks, before the delivery, are described in [[ref:sec-storeset]].)

> NOTE: If a subscriber callback throws, the exception propagates out of the outermost `set`. The reference implementation then leaves the remaining entries in the queue, so that no later `set` of any store in the realm delivers notifications. Implementations should discard the queued notifications when the exception propagates. The state of stores after a subscriber callback threw is implementation-defined; it is not tested, because the reference behavior would affect every later test in the same realm.

## SafeNotEqual ( a, b ) {#sec-safenotequal}

```algorithm
SafeNotEqual(a, b)
1. Return the negation of SafeEquals(a, b) ([[ref:sec-safeequals]]).
```

A store treats a new value as a change when SafeNotEqual(old value, new value) is true: every object and function is a change, even the same one, `NaN` replacing `NaN` is not, and other values are compared with `===`.

- [[req:lib.store.safe-not-equal]] Writing a value to a store whose current value is a primitive MUST notify subscribers only if the new value is not `===` to it, except that writing `NaN` when the value is `NaN` MUST NOT notify; writing any value when the current value is an object or a function MUST notify.

## SubscribeToStore ( store, run [ , invalidate ] ) {#sec-subscribetostore}

`derived` and `get` subscribe to the stores they are given with this operation. It extends Subscribe ([[ref:sec-subscribe]]) with the optional invalidate argument and with nullish stores.

```algorithm
SubscribeToStore(store, run, invalidate)
1. If store is undefined or null, then
   a. Perform ? Call(run, undefined, « undefined »).
   b. If invalidate is present, perform ? Call(invalidate, undefined, « undefined »).
   c. Return a new function that does nothing.
2. Let result be ? Untrack(() => Invoke(store, "subscribe", « run, invalidate »)), where an absent invalidate is passed as undefined.
3. Let unsubscribe be ? GetV(result, "unsubscribe").
4. If ToBoolean(unsubscribe) is true, return a new function that performs ? Invoke(result, "unsubscribe").
5. Return result.
```

Because the call of `subscribe` (and therefore of the store's start function, [[ref:sec-store-writable]]) is made inside Untrack ([[ref:sec-untrack]]), the signals it reads do not become dependencies of the active reaction, and the sources it writes are not checked for unsafe mutation ([[ref:sec-checkmutation]]).

- [[req:lib.store.subscribe-to-store]] `get` and `derived` MUST accept a store whose `subscribe` returns an object with an `unsubscribe` method, and MUST call that method, with the object as `this`, to unsubscribe.
- [[req:lib.store.untracked-subscribe]] Reads and writes of signals made by `subscribe`, or by a start function it calls, when it is called by `get` or `derived` MUST NOT add dependencies to the active reaction and MUST NOT throw `state_unsafe_mutation`.
