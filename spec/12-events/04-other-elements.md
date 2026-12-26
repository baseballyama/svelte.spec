---
id: sec-event-other-elements
title: Events on components and other elements
---

## Callback props {#sec-event-callback-props}

A component communicates events to its parent through **callback props**: props whose values are functions that the component calls. By convention their names start with `on`, but nothing in the language distinguishes them from other props ([[ref:sec-props-rune]]).

```svelte
<!-- Stepper.svelte -->
<script>
	let { onincrement } = $props();
</script>

<button onclick={() => onincrement?.(1)}>+</button>
```

- [[req:event.component.prop]] An attribute of a component whose name starts with `on` MUST be passed to the component as a prop like any other attribute: no listener is added to any element, the value is not restricted to expressions (`onclick="text"` passes the String `"text"`), and it is evaluated as a prop ([[ref:sec-props-reading]]), not as a handler expression.
- [[req:event.component.no-listener]] An event dispatched on an element rendered by a component MUST NOT call a function passed to the component as an `on`-prefixed prop, unless the component itself makes the event call it: by using the prop as an event attribute, by spreading it onto the element, or by calling it (or passing it to other code that calls it) in a handler of its own, as `Stepper` does in the example above.
- [[req:event.component.forward]] When a component spreads its props (or rest props) onto an element, the `on`-prefixed props become spread event handlers of that element ([[ref:sec-event-spread]]), so the parent's functions are called for the element's events.

The early error `attribute_invalid_event_handler` and the warning `attribute_global_event_reference` do not apply to attributes of components ([[ref:sec-event-attributes-early-errors]]).

## The svelte:element element {#sec-event-svelte-element}

- [[req:event.svelte-element]] The event attributes of a `svelte:element` MUST be handled as spread event handlers ([[ref:sec-event-spread]]): handlers for delegated event types without the `capture` suffix are delegated, the others are managed listeners on the element, and handler expressions are evaluated with the other attributes of the element. This includes the attribute named exactly `on`, which handles events whose type is the empty String and is not set as an attribute.

## Custom elements {#sec-event-custom-elements}

- [[req:event.custom-element]] An event attribute of a custom element (a regular element whose name contains a hyphen, [[ref:sec-custom-elements]]) MUST be handled like that of any other regular element: it adds a listener (or a delegated handler) and is not set as a property or attribute of the custom element.

## Special elements {#sec-event-special-elements}

Event attributes of `svelte:window`, `svelte:document` and `svelte:body` are never delegated: each adds a managed listener ([[ref:sec-addmanagedlistener]]) to the window, the document or the body element, which is removed when the component is destroyed. Their classification ([[ref:sec-eventattributetarget]]), handler functions ([[ref:sec-createhandlerfunction]]) and passive rule ([[ref:event.attach.passive]]) are those of this chapter; the rest is specified by [[ref:sec-special-elements]].

- [[req:event.special.after-delegated]] The handlers of bubble-phase event attributes of `svelte:body`, `svelte:document` and `svelte:window` MUST run after the delegated handlers of the same dispatch, in the order of the event path (body, then document, then window). When a delegated handler stops propagation, they MUST NOT run ([[ref:event.delegate.stop]]).
- [[req:event.special.parent-first]] The managed listeners that the event attributes of `svelte:window`, `svelte:document` and `svelte:body` of a component instance add MUST be requested with AddManagedListener ([[ref:sec-addmanagedlistener]]) when the instance is initialized, before any component that the instance renders is instantiated, whatever the position of the special element in the template. (For some event types an implementation may add the listener with a delay, [[ref:event.managed.pointer-timing]]; the order of the listeners of one type is the same.) So, for one object and phase, the handler of an ancestor component runs before the handlers of the components it renders, even when a child component comes before the special element in source order (listeners of one object run in the order in which they were added, [DOM](https://dom.spec.whatwg.org/#concept-event-listener-invoke)).
- [[req:event.special.failed-mount-teardown]] When instantiation throws during `mount` or `hydrate`, the managed listeners added by the event attributes of `svelte:window`, `svelte:document` and `svelte:body` of the instances created so far MUST be removed. When hydration fails on a mismatch and the implementation recovers by rendering the component on the client ([[ref:sec-hydration]]), each such event attribute MUST end up with exactly one managed listener.
