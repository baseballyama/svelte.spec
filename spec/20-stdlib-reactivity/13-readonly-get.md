---
id: sec-store-readonly-get
title: readonly and get
---

## readonly ( store ) {#sec-store-readonly}

```algorithm
readonly(store)
1. Let subscribe be ? Get(store, "subscribe").
2. Let bound be ? Invoke(subscribe, "bind", « store »).
3. Let O be OrdinaryObjectCreate(%Object.prototype%).
4. Perform ! CreateDataPropertyOrThrow(O, "subscribe", bound).
5. Return O.
```

- [[req:lib.store.readonly]] `readonly(store)` MUST return an object whose only own property is `subscribe`, a function that calls `store.subscribe` with store as the `this` value and the same arguments, and returns its result.

## get ( store ) {#sec-store-get}

```algorithm
get(store)
1. Let value be undefined.
2. Let run be a new function with parameter v whose steps are: set value to v.
3. Let unsubscribe be ? SubscribeToStore(store, run) ([[ref:sec-subscribetostore]]).
4. Perform ? Call(unsubscribe, undefined).
5. Return value.
```

`get` returns the last value that the store passed to run during the call of `subscribe`, or undefined if it passed none. When the store has no other subscribers, `get` starts and stops it.

- [[req:lib.store.get]] `get(store)` MUST subscribe to store, unsubscribe immediately, and return the last value passed synchronously to the run callback (undefined if none); when store is undefined or null it MUST return undefined.
