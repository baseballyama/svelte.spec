---
id: sec-custom-element-events
title: Events
---

A hosted component instance has two ways of emitting events to the users of its element:

- dispatching a DOM event on the element, which it obtains with `$host()` ([[ref:sec-host-rune]]); the event is an ordinary DOM event, delivered to listeners on the element (and, depending on its `bubbles` and `composed` flags, to its ancestors) as defined by [DOM](https://dom.spec.whatwg.org/#dispatching-events);
- in legacy mode or with the deprecated `createEventDispatcher` function, dispatching a *component event* ([[ref:sec-annex-b-legacy]]). For a hosted instance, the listeners of component events are the listeners added to the element with `addEventListener`, as specified in this clause.

## addEventListener and removeEventListener {#sec-host-event-listeners}

A host keeps a list of **component event registrations**, each a pair (type, listener) together with the component event callback registered on the instance for it.

### addEventListener ( type, listener, options ) {#sec-host-addeventlistener}

```algorithm
addEventListener(type, listener, options), called on host
1. Append listener to the list host.[[PendingListeners]][type] (creating it if needed).
2. If host.[[Instance]] is not empty, perform AddComponentEventListener(host, type, listener).
3. Perform ? HTMLElement.prototype.addEventListener.call(host, type, listener, options).
```

### removeEventListener ( type, listener, options ) {#sec-host-removeeventlistener}

```algorithm
removeEventListener(type, listener, options), called on host
1. Perform ? HTMLElement.prototype.removeEventListener.call(host, type, listener, options).
2. Remove listener from the list host.[[PendingListeners]][type], if it is there.
3. If host.[[Instance]] is not empty and host has a component event registration whose type is type and whose listener is listener, unregister its callback from host.[[Instance]] and remove the registration.
```

### AddComponentEventListener ( host, type, listener ) {#sec-addcomponenteventlistener}

```algorithm
AddComponentEventListener(host, type, listener)
1. Register, on host.[[Instance]], a component event callback for type that, when the instance dispatches a component event e of that type, performs ? Call(listener, an implementation-defined this value (Annex E), « e »).
2. Append the component event registration (type, listener) with that callback to the registrations of host.
```

When the same listener is added more than once for the same type (for example once with `capture: true` and once without), the number of component event registrations kept, and how many of them a removal removes, are implementation-defined (Annex E). When listener is not callable (an object with a `handleEvent` method, which `addEventListener` accepts for DOM events), the behavior of a component event dispatch is implementation-defined (Annex E); listeners that are objects still receive DOM events as defined by DOM.

- [[req:ce.event.dispatcher]] A component event dispatched by a hosted instance (with a dispatcher returned by `createEventDispatcher`) after its creation (step 12 of [[ref:sec-host-connected]]) MUST call every function listener added to the element for that event type with `addEventListener`, whether the listener was added before or after the instance was created, with a `CustomEvent` whose `detail` is the dispatched detail (null when it is undefined, the default value of `CustomEventInit`). An event dispatched during the creation, for example by the instance script, calls no listener of the element, because the listeners are registered on the instance after it was created (step 16). For an instance created when the element is connected again after an earlier instance of the element was destroyed, which of the listeners added before its creation are called is implementation-defined (see below and Annex E); listeners added after its creation are called.
- [[req:ce.event.dispatcher-not-dom]] Such a component event MUST NOT be dispatched as a DOM event: listeners on ancestors of the element are not called.
- [[req:ce.event.dom-listener]] A listener added with `addEventListener` MUST also be added as an ordinary DOM event listener, so that DOM events dispatched on the element (for example with `$host().dispatchEvent(...)`, or a `click` that bubbles out of the shadow root) reach it.
- [[req:ce.event.remove]] A listener removed with `removeEventListener` while the instance exists MUST no longer be called for component events of the type it was removed for by that instance. For an instance created later, when the element is connected again, a listener that was removed while an earlier instance existed is one of the listeners added before its creation, whose calls [[ref:ce.event.dispatcher]] leaves implementation-defined.
- [[req:ce.event.registration-per-type]] Component event registrations MUST be kept per event type: removing a listener for one type MUST NOT remove a registration of the same listener for another type.
- [[req:ce.event.remove-before-creation]] A listener added and then removed with `removeEventListener` before the instance is created MUST NOT be called for component events of the instance.

> NOTE: The reference implementation does not forget a listener that is removed before the instance exists, and still calls it for component events. The same defect was fixed for Svelte 4 in sveltejs/svelte#13556 (commit 82861641438c13dcfcb515766d975970baea0f52 on the `svelte-4` branch, released in 4.2.20): its `removeEventListener` also removes the listener from the list of pending listeners. That fix was not ported to Svelte 5. This specification requires the Svelte 4 behavior.

> NOTE: The reference implementation also keeps at most one registration per listener function, whatever the type, in a map introduced by sveltejs/svelte#8457 (commit d083f8a3f2711ebc1a7adb4e47cdf03f90a30922): adding the same function for the types `a` and `b` and then removing it for `a` removes the registration for `b`, and the function is still called for `a`. The fix of sveltejs/svelte#13556 does not change this. This specification requires removal per type, as DOM does.

Steps 1 and 2 register the component event callback whatever the options of the call: `once`, `passive`, `capture` and `signal` apply to the DOM listener of step 3 only. A listener added with `once`, or with a signal that is aborted (also one that was already aborted when it was added), is therefore no longer called for DOM events, but is still called for component events until it is removed with `removeEventListener` (tests `90-formal-elements-opts/host-001` and `host-004`, [[ref:sec-annex-d-elements-r1920b-opts]]). A listener added for a type that is both a component event and a DOM event dispatched on the element is called once for each. Which listeners of component events are kept when an instance is destroyed and a new one is created after the element is connected again is implementation-defined (Annex E), also for a listener that was removed while the earlier instance existed: the reference implementation calls it on the new instance, because its `removeEventListener` unregisters the callback from the instance but keeps the listener in its list of pending listeners, which the next `connectedCallback` registers again (`custom-element.js`, 5.59.2).

## Event attributes on custom elements {#sec-custom-element-event-attributes}

In a template, an attribute whose name starts with `on` on a custom element is an event attribute and adds an event listener ([[ref:event.custom-element]]); it is never passed as a prop. A custom element component should therefore not have props whose names start with `on` if they are to be set from Svelte templates.
