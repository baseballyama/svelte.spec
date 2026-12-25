---
id: sec-svelte-events
title: The svelte/events module
---

The module `svelte/events` exports the function `on`, which adds an event listener that takes part in event delegation ([[ref:sec-events]]) in the same way as the listener of a non-delegated event attribute. A handler added with `addEventListener` runs before the delegated handlers of the descendants of its node, because delegated handlers run at the delegation root; a handler added with `on` runs after them, in document order.

- [[req:lib.events.exports]] The module `svelte/events` MUST export the function `on`.

## on ( target, type, handler [ , options ] ) {#sec-events-on}

```algorithm
on(target, type, handler, options)
1. If options is undefined, set options to a new empty object.
2. Return AddManagedListener(target, type, handler, options) ([[ref:sec-addmanagedlistener]]).
```

The result is a function that removes the listener.

- [[req:lib.events.on.listener]] `on(target, type, handler)` MUST add a listener for events of type *type* to *target*, which may be any `EventTarget` (an element, `window`, `document`, a `MediaQueryList`, ...), and MUST call `handler` with the event as its only argument and the target as its this value.
- [[req:lib.events.on.remove]] The function returned by `on` MUST remove the listener when called; calling it more than once has no further effect.
- [[req:lib.events.on.order]] A bubble-phase listener added with `on` to an ancestor of the event target MUST be called after the delegated handlers (`onclick` and other delegated event attributes, [[ref:sec-event-delegation]]) of the nodes between the target and that ancestor ([[ref:event.delegate.managed-boundary]]).
- [[req:lib.events.on.stop]] When a delegated handler of a descendant stops propagation, a bubble-phase listener added with `on` to an ancestor MUST NOT be called ([[ref:event.delegate.stop-managed]]), unless propagation was already stopped when the delegated handlers were run on behalf of that listener. This happens when a listener of the same ancestor that runs earlier, for example one added with `addEventListener`, stopped it (step 1 of [[ref:sec-dispatchdelegated]]); the listener added with `on` MUST then be called, as every later listener of that node is.
- [[req:lib.events.on.options]] The options object MUST be passed to `addEventListener` and `removeEventListener`, so `once`, `passive` and `signal` have their DOM meaning.
- [[req:lib.events.on.capture]] When the `capture` option is true, the listener MUST be a capture listener and MUST be called before any delegated handler of the same dispatch.
- [[req:lib.events.on.untracked]] The handler MUST be called with no active reaction and no active effect: signals that it reads do not become dependencies of a reaction, even when the event is dispatched synchronously while a reaction runs.

For event types whose name starts with `pointer` or `touch`, and for `wheel`, the listener may be added after a delay ([[ref:event.managed.pointer-timing]]).
