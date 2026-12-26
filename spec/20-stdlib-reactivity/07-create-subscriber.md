---
id: sec-createsubscriber
title: createSubscriber
---

`createSubscriber(start)` connects an external, event-based source of values to the reactivity model. It returns a function *subscribe*. A getter that calls *subscribe* before reading the external value becomes a reactive read: while at least one reaction has called *subscribe*, the external source is observed (through *start*), and every call of the *update* function passed to *start* re-runs those reactions.

## createSubscriber ( start ) {#sec-createsubscriber-function}

In the client variant:

```algorithm
createSubscriber(start)
1. Let state be a new record { [[Count]]: 0, [[VersionSource]]: CreateUnownedSource(0), [[Stop]]: undefined }.
2. Let subscribe be a new built-in function with no parameters whose steps are:
   a. If IsTrackingContext() is false, return undefined.
   b. Perform Get(state.[[VersionSource]]).
   c. Perform ? CreateEffect(render, effectFn), where effectFn is a new function with no parameters whose steps are:
      i. If state.[[Count]] is 0, then
         1. Let update be a new built-in function with no parameters whose steps are:
            a. Perform ? CheckMutation(state.[[VersionSource]]).
            b. Perform IncrementSource(state.[[VersionSource]]).
            c. Return undefined.
         2. Set state.[[Stop]] to ? Untrack(() => Call(start, undefined, « update »)).
      ii. Set state.[[Count]] to state.[[Count]] + 1.
      iii. Return a new function teardown with no parameters whose steps are:
         1. Queue an internal task for the microtask flush ([[ref:sec-flush]]) whose steps are:
            a. Set state.[[Count]] to state.[[Count]] - 1.
            b. If state.[[Count]] is 0, then
               i. If state.[[Stop]] is neither undefined nor null, perform ? Call(state.[[Stop]], undefined).
               ii. Set state.[[Stop]] to undefined.
               iii. Perform ? CheckMutation(state.[[VersionSource]]) and IncrementSource(state.[[VersionSource]]).
   d. Return undefined.
3. Return subscribe.
```

The render effect of step 2.c is a child of the reaction that called *subscribe* ([[ref:sec-createeffect]]), so it is destroyed, and its teardown runs, when that reaction re-runs or is destroyed. The count is decremented only in a later task, so that a reaction that re-runs and calls *subscribe* again keeps the subscription instead of stopping and restarting it. The increment of step 2.c.iii.1.b.iii makes deriveds that read the version while subscribed re-evaluate when they are read again after a new subscription, instead of reusing a value computed while the external source was not observed.

In the server variant, `createSubscriber(start)` returns a function that does nothing and returns undefined; start is never called.

- [[req:lib.reactivity.subscriber.untracked]] Calling *subscribe* while IsTrackingContext() is false MUST NOT call start and MUST NOT record a dependency.
- [[req:lib.reactivity.subscriber.start]] When *subscribe* is called in a reaction and no subscription is active, start MUST be called once, synchronously, with a single argument *update*. If start itself reads a derived that calls the same *subscribe*, directly or through other deriveds, no subscription is active yet during that nested call ([[Count]] is still 0), so the nested call MUST call start again.
- [[req:lib.reactivity.subscriber.shared]] While a subscription is active, further calls of *subscribe* (from the same or other reactions) MUST NOT call start again.
- [[req:lib.reactivity.subscriber.update]] Calling *update* MUST re-run every reaction that called *subscribe* and is still connected, including an effect that is running and has already called *subscribe*. A derived that is being evaluated when *update* is called, and that has already called *subscribe* in that evaluation, is excepted: the call does not make it evaluate again, and it keeps the value of that evaluation until *update* is called again or another dependency changes. So is a derived that is being evaluated when *update* is called and that has read, in that evaluation, a derived that called *subscribe*: the call alone does not make it evaluate again, but the derived that it read MUST be evaluated again when it is next read.

> NOTE: The exception for deriveds follows from SetDerivedValue, which makes the derived clean at the end of its evaluation ([[ref:sec-commitdependencies]]); a derived is expected to have no side effects. For effects, the reference implementation loses an update that an event listener makes during the first run of the effect, and one that a derived makes that the effect evaluates after it called *subscribe* ([[ref:sec-annex-f-inv-read-version]]). It evaluates a derived that creates its own subscriber without end when an exception ended an earlier flush ([[ref:sec-annex-f-subscriber-after-error]]).

- [[req:lib.reactivity.subscriber.update-unsafe]] Calling *update* while a derived is evaluated in a runes component, outside `untrack`, MUST throw a runtime error with code `state_unsafe_mutation` (step 2.c.i.1.a, [[ref:sec-checkmutation]]); inside `untrack` it MUST NOT throw, and MUST behave as described by [[ref:lib.reactivity.subscriber.update]].
- [[req:lib.reactivity.subscriber.start-untracked]] Reads made by start MUST NOT become dependencies of the reaction that called *subscribe*.
- [[req:lib.reactivity.subscriber.stop]] When every reaction that called *subscribe* has been destroyed, or has re-run without calling *subscribe*, the function returned by start (if any) MUST be called exactly once, after the synchronous execution that destroyed the last reaction (at the latest at the next microtask checkpoint); a later call of *subscribe* in a reaction MUST call start again.
- [[req:lib.reactivity.subscriber.rerun]] A reaction that re-runs and calls *subscribe* again MUST keep the active subscription: neither the stop function nor start is called.
- [[req:lib.reactivity.subscriber.resubscribe-derived]] A derived that calls *subscribe* and was read while subscribed MUST be re-evaluated when it is read in a new subscription after the previous one stopped.
- [[req:lib.reactivity.subscriber.server]] In the server variant, *subscribe* MUST NOT call start.

The error of [[ref:lib.reactivity.subscriber.update-unsafe]] is also thrown when *update* is reached indirectly, for example by `fromStore` ([[ref:sec-store-fromstore]]) when a store's `set` is called while a derived is evaluated. The error then propagates out of a store subscriber callback, which leaves the store notification queue in an implementation-defined state ([[ref:sec-store-notification-queue]]); this case is therefore not tested.
