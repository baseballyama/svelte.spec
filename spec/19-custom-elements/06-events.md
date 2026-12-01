---
id: sec-custom-element-events
title: Events
---

A hosted component instance has two ways of emitting events to the users of its element:

- dispatching a DOM event on the element, which it obtains with `$host()` ([[ref:sec-host-rune]]); the event is an ordinary DOM event, delivered to listeners on the element (and, depending on its `bubbles` and `composed` flags, to its ancestors) as defined by [DOM](https://dom.spec.whatwg.org/#dispatching-events);
- in legacy mode or with the deprecated `createEventDispatcher` function, dispatching a *component event* ([[ref:sec-annex-b-legacy]]). For a hosted instance, the listeners of component events are the listeners added to the element with `addEventListener`, as specified in this clause.

## addEventListener and removeEventListener {#sec-host-event-listeners}

```algorithm
addEventListener(type, listener, options), called on host
1. Append listener to the list host.[[PendingListeners]][type] (creating it if needed).
2. If host.[[Instance]] is not empty, perform AddComponentEventListener(host, type, listener).
3. Perform ? HTMLElement.prototype.addEventListener.call(host, type, listener, options).

removeEventListener(type, listener, options), called on host
1. Perform ? HTMLElement.prototype.removeEventListener.call(host, type, listener, options).
2. If host.[[Instance]] is not empty and host has a component event registration for listener, remove that registration.

AddComponentEventListener(host, type, listener)
1. Register, on host.[[Instance]], a component event callback for type that, when the instance dispatches a component event e of that type, calls listener with host as the this value and e as argument.
2. Remember the registration for listener on host.
```

- [[req:ce.event.dispatcher]] A component event dispatched by a hosted instance (with a dispatcher returned by `createEventDispatcher`) MUST call every listener added to the element for that event type with `addEventListener`, whether the listener was added before or after the instance was created, with a `CustomEvent` whose `detail` is the dispatched detail.
- [[req:ce.event.dispatcher-not-dom]] Such a component event MUST NOT be dispatched as a DOM event: listeners on ancestors of the element are not called.
- [[req:ce.event.dom-listener]] A listener added with `addEventListener` MUST also be added as an ordinary DOM event listener, so that DOM events dispatched on the element (for example with `$host().dispatchEvent(...)`, or a `click` that bubbles out of the shadow root) reach it.
- [[req:ce.event.remove]] A listener removed with `removeEventListener` while the instance exists MUST no longer be called for component events.
- [[req:ce.event.remove-before-creation]] A listener added and then removed with `removeEventListener` before the instance is created MUST NOT be called for component events of the instance.

> NOTE: The reference implementation does not forget a listener that is removed before the instance exists, and still calls it for component events. This specification requires the behavior above.

A listener added for a type that is both a component event and a DOM event dispatched on the element is called once for each. Which listeners of component events are kept when an instance is destroyed and a new one is created after the element is connected again is implementation-defined (Annex E).

## Event attributes on custom elements {#sec-custom-element-event-attributes}

In a template, an attribute whose name starts with `on` on a custom element is an event attribute and adds an event listener ([[ref:event.custom-element]]); it is never passed as a prop. A custom element component should therefore not have props whose names start with `on` if they are to be set from Svelte templates.
