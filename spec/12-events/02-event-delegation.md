---
id: sec-event-delegation
title: Event delegation and listener order
---

For the delegated event types ([[ref:sec-isdelegatedeventtype]]), the handlers of event attributes of regular elements are not run by listeners on the elements themselves. Instead, the element records its handler ([[ref:sec-setdelegatedhandler]]), and a listener at the root of the application, the **delegation root**, walks the path of the event and calls the recorded handlers ([[ref:sec-dispatchdelegated]]). Listeners added through the runtime, called **managed listeners** ([[ref:sec-addmanagedlistener]]), take part in the same walk, so that their order relative to delegated handlers is the order that per-element listeners would have.

This clause uses the DOM terms [event path](https://dom.spec.whatwg.org/#event-path), [`composedPath()`](https://dom.spec.whatwg.org/#dom-event-composedpath), [stop propagation flag](https://dom.spec.whatwg.org/#stop-propagation-flag) and [`currentTarget`](https://dom.spec.whatwg.org/#dom-event-currenttarget). The runtime associates two internal slots with an Event object: [[DelegationHandledAt]] (initially empty) and [[DelegationStoppedAt]] (initially empty).

## Delegated handlers {#sec-delegated-handlers}

### SetDelegatedHandler ( el, type, handler ) {#sec-setdelegatedhandler}

```algorithm
SetDelegatedHandler(el, type, handler)
1. Set the delegated handler of el for type to handler (replacing any previous one). handler may be undefined or null, meaning that el has no delegated handler for type.
2. Ensure that every delegation root, existing or created later, listens for type ([[ref:sec-createdelegationroot]]).
3. Return unused.
```

An element has at most one delegated handler per event type.

## Delegation roots {#sec-delegation-roots}

### CreateDelegationRoot ( target ) {#sec-createdelegationroot}

`mount` and `hydrate` ([[ref:sec-mount]]) perform CreateDelegationRoot(target) for their target, after the component has been instantiated. The returned function is called when the component is unmounted.

```algorithm
CreateDelegationRoot(target)
1. Let doc be the global document: the `document` of the global object of the realm in which the runtime runs (which is not necessarily the node document of target).
2. For each delegated event type type that some component of the program has registered with SetDelegatedHandler, now or later, do
   a. For each node of « target, doc », do
      i. If node does not already have a delegation listener for type, add one: node.addEventListener(type, L, { passive: IsPassiveEventType(type) }), where L is a function that, called with event and this value node, performs ? DispatchDelegated(node, event).
3. Return a function that removes the delegation listeners of each node of « target, doc » for which no other delegation root still needs them (another root with the same target, or, for doc, any other root).
```

The listener on doc catches events from elements that user code moved out of target to elsewhere in the document; the listener on target catches events whose propagation stops between target and doc, and events that never reach doc at all. In particular, target may be a ShadowRoot (or an element inside a shadow tree): an event that is not composed does not leave the shadow tree, so only the listener on target runs the delegated handlers for it, while a composed event also reaches doc (with step 7 of DispatchDelegated ensuring that each delegated handler still runs once).

When the node document of target is not the global document (for example a document created with `document.implementation.createHTMLDocument()`, or the document of another browsing context), the algorithm above adds no delegation listener to that node document, so events of elements that user code moves out of target to elsewhere in that node document reach no delegation listener. An implementation MAY additionally listen on the node document of target in that case; whether it does is implementation-defined ([[ref:sec-annex-e-events]]).

## Dispatching delegated handlers {#sec-dispatching-delegated-handlers}

### DispatchDelegated ( boundary, event ) {#sec-dispatchdelegated}

DispatchDelegated runs the delegated handlers for event of the nodes of the event path from the innermost not yet handled node up to, but excluding, boundary. It is called by delegation listeners and by managed listeners.

```algorithm
DispatchDelegated(boundary, event)
1. Let wasStopped be true if the stop propagation flag of event is set, and false otherwise.
2. If wasStopped is true and event.[[DelegationStoppedAt]] is boundary, return unused.
3. If wasStopped is false, set event.[[DelegationStoppedAt]] to empty.
4. Let path be event.composedPath().
5. Let index be 0.
6. Let handledAt be event.[[DelegationHandledAt]].
7. If handledAt is not empty, then
   a. Let atIndex be the index of handledAt in path, or -1.
   b. If atIndex is not -1, and boundary is the global document or the global object (the Window), then
      i. Set event.[[DelegationHandledAt]] to boundary.
      ii. Return unused.
   c. Let boundaryIndex be the index of boundary in path, or -1.
   d. If boundaryIndex is -1, return unused.
   e. If atIndex is not -1 and atIndex ≤ boundaryIndex, set index to atIndex.
8. Let current be path[index], or event.target if path is empty.
9. If current is boundary, return unused.
10. Let savedReaction be ActiveReaction and savedEffect be ActiveEffect. Set ActiveReaction and ActiveEffect to null.
11. While event's dispatch has not returned, the currentTarget attribute of event returns current (or the node document of boundary if current is null).
12. Let errors be a new empty List.
13. Repeat, while current is not null and current is not boundary,
    a. Let handler be the delegated handler of current for event.type, if any.
    b. If handler is neither undefined nor null, and either current is event.target or current has no property `disabled` whose value is truthy, then
       i. Let result be Call(handler, current, « event »).
       ii. If result is a throw completion, append its value to errors.
    c. If the stop propagation flag of event is set, then
       i. If wasStopped is false, set event.[[DelegationStoppedAt]] to boundary.
       ii. Exit the loop.
    d. Set index to index + 1.
    e. Set current to path[index] if index < the length of path, and to null otherwise.
14. Set event.[[DelegationHandledAt]] to boundary. The currentTarget attribute of event returns the host's value again. Set ActiveReaction to savedReaction and ActiveEffect to savedEffect.
15. If errors is not empty, then
    a. For each element err of errors other than the first, queue a microtask that throws err.
    b. Throw errors[0].
16. Return unused.
```

Step 7 makes each delegated handler run at most once per dispatch even when several boundaries are crossed, and lets a later boundary continue from the node where an earlier one stopped (inclusive), because a boundary never runs its own delegated handler. Step 13.b skips the handlers of disabled ancestors, since a disabled form control does not receive the events of its descendants.

## Managed listeners {#sec-managed-listeners}

### AddManagedListener ( target, type, handler, options ) {#sec-addmanagedlistener}

A managed listener is added by AttachEventAttribute for non-delegated event attributes ([[ref:sec-attacheventattribute]]), by event handlers of spread attributes ([[ref:sec-event-spread]]), by event attributes of `svelte:window`, `svelte:document` and `svelte:body`, and by the `on` function of `svelte/events` ([[ref:sec-svelte-events]]).

```algorithm
AddManagedListener(target, type, handler, options)
1. Let L be a new function that, called by the host with this value thisArg and argument event, performs:
   a. If options.[[Capture]] is not true, perform ? DispatchDelegated(target, event).
   b. If options.[[Capture]] is true, or event.[[DelegationStoppedAt]] is not target, then
      i. Let savedReaction be ActiveReaction and savedEffect be ActiveEffect. Set ActiveReaction and ActiveEffect to null.
      ii. Let result be Call(handler, thisArg, « event »).
      iii. Set ActiveReaction to savedReaction and ActiveEffect to savedEffect.
      iv. Return ? result.
2. Add L as a listener: target.addEventListener(type, L, options), where options.[[Capture]] and options.[[Passive]] (if present) give the `capture` and `passive` members.
3. Return a function that, when called, removes L: target.removeEventListener(type, L, options). If L has not been added yet (see below), it is never added.
```

For event types whose name starts with `pointer` or `touch`, and for `wheel`, an implementation MAY delay step 2 until the next microtask checkpoint or the next Flush ([[ref:sec-flush]]), whichever comes first. The delay does not extend beyond the time at which the actions and attachments of an element run: the managed listeners of the event attributes of an element are added before that ([[ref:event.attach.before-actions]]), also when those run in the same Flush.

## Requirements {#sec-event-delegation-requirements}

The following requirements are consequences of the algorithms above, stated separately so that each can be tested.

A requirement that delegated handlers run is about an Event object that has not been dispatched before; whether they run for an object that is dispatched again is the subject of [[ref:event.delegate.redispatch]] only. The requirements that a delegated handler run at most once, or once, per dispatch ([[ref:event.delegate.path-order]], [[ref:event.delegate.shadow-root]], [[ref:event.delegate.nested-roots]]) do not apply to an event whose path contains a node assigned to a slot of a closed shadow tree in which a delegation root or a bubble-phase managed listener handles the event: how often the handlers of that node and of its light DOM descendants run is then implementation-defined ([[ref:sec-annex-e-events]]).

> NOTE: The boundary inside that closed shadow tree runs the handlers of the slotted nodes. `composedPath()` at the next boundary outside omits the inner boundary but contains these nodes, so step 7 of [[ref:sec-dispatchdelegated]] cannot tell that they were handled, and their handlers run again. With an open shadow tree each handler runs once.

- [[req:event.delegate.bubbles-only]] A delegated handler MUST NOT run for an event that does not bubble (for example `new MouseEvent('click')` without `bubbles: true` dispatched on the element), since such an event never reaches the delegation root.
- [[req:event.delegate.path-order]] For one dispatch, delegated handlers MUST run in the order of the event path, from the target outwards, each at most once.
- [[req:event.delegate.after-native]] The delegated handlers of the nodes between the event target (inclusive) and the delegation root MUST run after the listeners added with `addEventListener` (not managed listeners) on those nodes, in both phases: a native bubble-phase listener on an ancestor of the target runs before the target's delegated handler. The delegated handlers that a bubble-phase managed listener on one of these nodes runs first ([[ref:event.delegate.managed-boundary]]) are excepted: they run when that listener is invoked, and so before the native bubble-phase listeners that the DOM invokes after it (those added later to the same node, and those of the nodes further out).
- [[req:event.delegate.root-listener-order]] At the mount target itself, bubble-phase listeners that user code adds with `addEventListener` after `mount` or `hydrate` has returned and after the event type was registered with SetDelegatedHandler ([[ref:sec-setdelegatedhandler]]) MUST run after the delegated handlers of the nodes between the event target (inclusive) and the mount target. When the type is first registered after user code has added its listener ([[ref:event.delegate.late-registration]]), the delegation listener is added later than that listener, and the delegated handlers that this delegation listener runs MUST run after it. (These do not include the handlers that a managed listener added to the mount target before that listener, or a managed listener or a delegation root on a node inside the mount target, has run already, [[ref:event.delegate.managed-boundary]].)
- [[req:event.delegate.capture-first]] Capture-phase listeners, including the handlers of event attributes with the `capture` suffix, MUST run before any delegated handler of the same dispatch.
- [[req:event.delegate.managed-boundary]] When a bubble-phase managed listener on a node N is invoked, the delegated handlers of the nodes between the target and N (excluding N) that have not run yet MUST run first, up to the first that stops propagation, and then the listener's handler (unless one of them stopped propagation, [[ref:event.delegate.stop-managed]]). So the handler of `on(ancestor, 'click', fn)` runs after the delegated `onclick` handlers of its descendants and before those of its own ancestors (inside an application whose mount target is the global document, those of its ancestors do not run, [[ref:event.delegate.nested-roots]]). When N is the global document or the Window, and a boundary on the event path that N sees has already handled the event, no delegated handler runs first (step 7.b of [[ref:sec-dispatchdelegated]]). If propagation of the event was already stopped when the managed listener is invoked (by a listener that the DOM called before it on N), only the delegated handler of the innermost of those nodes runs first, if it has one (steps 1 and 13.c of [[ref:sec-dispatchdelegated]]); the managed listeners of N that are invoked after that one run no delegated handler (step 9). If a delegated handler throws, the listener's handler does not run (step 1.a of [[ref:sec-addmanagedlistener]]). (Inside an application, an event attribute of an ancestor that is not delegated listens either to a type that is not delegated or in the capture phase, so the same type is never delegated for a descendant; the event attributes of `svelte:window`, `svelte:document` and `svelte:body` are covered by [[ref:event.special.after-delegated]].)
- [[req:event.delegate.same-node]] The delegated handler of a node N MUST run after the managed and native listeners added to N itself and before the bubble-phase managed listeners of N's ancestors.
- [[req:event.delegate.stop]] When a delegated handler stops propagation (`stopPropagation()` or `stopImmediatePropagation()`), the delegated handlers of nodes further out on the path MUST NOT run, and the event MUST NOT propagate beyond the boundary at which the delegated handler ran (listeners on `document` do not run).
- [[req:event.delegate.stop-managed]] When the delegated handler of a descendant of N stops propagation while the delegated handlers are run on behalf of a managed listener of N, the handlers of all bubble-phase managed listeners of N MUST NOT be called for that dispatch, unless propagation was already stopped by an earlier listener of N. The same holds when the delegation listener of N ([[ref:sec-createdelegationroot]]) runs the delegated handler that stops propagation. When the handler of a managed listener of N itself calls `stopPropagation()`, the other listeners of N still run, as for native listeners; when it calls `stopImmediatePropagation()`, the listeners of N that the DOM would invoke after it do not run.
- [[req:event.delegate.native-stop]] When a native listener on a node below the delegation root stops propagation, the delegated handlers of that node and of the nodes between it and the root MUST NOT run.
- [[req:event.delegate.current-target]] While a delegated handler runs, `event.currentTarget` MUST be the element whose handler runs. After the delegated handlers have run, `event.currentTarget` MUST again return the value given by the DOM (null once the dispatch is over).
- [[req:event.delegate.disabled]] The delegated handler of an element that has a truthy `disabled` property MUST NOT run for an event whose target is a descendant of that element; it runs for an event whose target is the element itself.
- [[req:event.delegate.errors]] When a delegated handler throws, the delegated handlers of the nodes further out on the path MUST still run; the first exception is then thrown from the delegation listener (and is reported as an exception thrown by an event listener), and each further exception is thrown in a separate microtask. This holds for any thrown value, including falsy values such as `0`, `''`, `false`, `null` and undefined.

> NOTE: The reference implementation keeps the first exception in a variable and tests it for truthiness. A falsy thrown value is therefore never reported when it is the only one, and when it is followed by a truthy one, the truthy one is thrown from the listener as if it were the first. This specification requires every thrown value to be reported, as step 15 of DispatchDelegated does ([[ref:event.delegate.errors]]). The truthiness test was introduced by sveltejs/svelte#11840 (commit 9d2ecc1d7), a refactoring for speed; before it, handlers ran in a `try`/`finally` that propagated a thrown value whatever it was. No issue is known to report it.

- [[req:event.delegate.outside-root]] When the node document of the mount target is the global document ([[ref:sec-createdelegationroot]]), a delegated handler MUST run for a bubbling event dispatched on its element after user code has moved the element out of the mount target to another place in the tree of that document (not into a shadow tree), as long as the component is mounted and no listener stops the propagation of the event before it reaches the document.

> NOTE: The requirement is about events dispatched on the moved element. For an event dispatched on a descendant of the moved element when the moved element is itself the mount target of another application, the delegation root of that application handles the event first, and step 7.b of DispatchDelegated then makes the delegation listener of the document return without running the delegated handlers of the nodes from the moved element outwards, including the moved element's own handler: its root is not on the path, so [[ref:event.delegate.nested-roots]] does not apply either. The reference implementation behaves the same (`events.js`, 5.59.2).

- [[req:event.delegate.late-registration]] A delegated event type that is first registered with SetDelegatedHandler after a delegation root was created (for example by a component whose module is evaluated after `mount`, through a dynamic `import()`, or by a spread event handler whose key first appears in the merged object after the element was created) MUST be dispatched to the delegated handlers below that root, as step 2 of CreateDelegationRoot requires.
- [[req:event.delegate.shadow-root]] When the mount target is a ShadowRoot, the delegated handlers of the elements inside it MUST run for a bubbling event dispatched on one of those elements, whether or not the event is composed, and each MUST run once per dispatch.
- [[req:event.delegate.nested-roots]] When a component is mounted inside an element rendered by another mounted component, and neither mount target is the global document, an event that crosses both delegation roots and whose propagation is not stopped MUST run each delegated handler on its path once.
- [[req:event.delegate.redispatch]] When user code dispatches the same Event object again, and the previous dispatch of that object, on a node other than the global document, reached the document's delegation listener without having been stopped, the delegated handlers of the elements that lie in a mount target other than the global document MUST run again. Whether delegated handlers run in the other cases is implementation-defined ([[ref:sec-annex-e-events]]).

> NOTE: When the outer mount target is the global document itself, step 7.b of DispatchDelegated returns at that root as soon as an inner delegation root or managed listener has handled the event, because the delegation listener of the document serves as the fallback for moved elements. The delegated handlers of the outer application that lie outside the inner boundary then do not run.

> NOTE: The previous dispatch does not reach the document when a handler or a listener stops it, when the event is not composed and is dispatched inside a shadow tree, or when its target is not in the document. [[DelegationHandledAt]] then stays at the last delegation root. For an element that user code moved out of every mount target, the document is the only delegation root, and step 7.b makes a second dispatch of the same object return there.

> NOTE: When the previous dispatch was stopped by a delegated handler, [[DelegationHandledAt]] is left at the delegation root, and by step 7 the next dispatch of the same object runs no delegated handler at that root (if it then reaches the document, that resets the slot, so the dispatch after it runs them again). This is a known limitation of the reference implementation. Whether delegated handlers run in that case is implementation-defined ([[ref:sec-annex-e-events]]); an implementation MAY start the walk at index 0 instead.

> NOTE: In the reference implementation, step 7.e is performed even when atIndex is -1, that is when the node at which an earlier walk of the same Event object ended is not on the path that the current boundary sees (for example after a delegated handler stopped propagation in one application and user code dispatches the same object on an element of another application, or, in a single dispatch, when a delegation root is inside a closed shadow root whose host is inside another delegation root, so that `composedPath()` at the outer root omits the inner one). The walk then starts before the target, and the target's delegated handler runs twice in one dispatch. This is a regression of 5.55.10, introduced by sveltejs/svelte#18268 (commit 04d408b29), which replaced the walk by parent nodes with a walk of the event path by index, so that a start index of -1 reaches index 0 after the fallback to the target; the description of that pull request names one intended difference, and this is not it. Until 5.55.9 each handler ran once. (The unguarded -1 itself dates from sveltejs/svelte#12024, commit 0119f2512.) The comment of that code states that the check exists so that nested applications do not "trigger events multiple times". This specification requires each delegated handler to run at most once per dispatch ([[ref:event.delegate.path-order]]), also in this case.

- [[req:event.delegate.this]] A delegated handler MUST be called with the element as the this value and the event as its only argument (see [[ref:event.handler.this-and-arguments]]).
- [[req:event.managed.pointer-timing]] A managed listener for a `pointer`, `touch` or `wheel` event type MUST be added no later than the next microtask checkpoint or the end of the next Flush after AddManagedListener (for an event attribute of an element, also before the actions and attachments of the element run, [[ref:event.attach.before-actions]]), also when it is requested in the callback of a `flushSync` call that throws; if it is removed before it was added, it MUST never receive events.

> NOTE: The reference implementation does not add a listener that is requested in the callback of `flushSync` when the callback throws, nor the listeners of these types that are requested afterwards, until a later Flush. This is a defect ([[ref:sec-annex-f-pointer-flush-sync-throws]]); the test `12-events/pointer-listener-after-failed-flush-sync` is an expected failure.

> NOTE: Because delegated handlers run at the delegation root, a handler added with `addEventListener` inside the application runs before the `onclick` handlers of its descendants, and calling `stopPropagation()` in it prevents them from running. The `on` function of `svelte/events` adds a managed listener and avoids both effects.
