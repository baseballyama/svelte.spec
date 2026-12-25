---
id: sec-event-spread
title: Event handlers in spread attributes
---

An element that has at least one spread attribute, and every `svelte:element`, applies all its attributes together as one merged object ([[ref:sec-applyspreadattributes]]). Properties of that object whose key starts with exactly `on` (case-sensitively), including the key `on` itself, are **spread event handlers**; this includes the event attributes written explicitly on such an element, which are entered into the merged object under their names.

```svelte
<script>
	let { children, ...rest } = $props();
</script>

<button {...rest} onclick={() => console.log('local')}>{@render children()}</button>
```

## Runtime semantics: client {#sec-event-spread-client}

### ApplySpreadEventHandler ( el, key, value, previous ) {#sec-applyspreadeventhandler}

ApplySpreadEventHandler is performed by ApplySpreadAttributes for each key k of the merged object that starts with exactly `on` (including the key `on`, whose event type is the empty String, [[ref:event.attr.empty-type]]), when the value of k differs from its previous value, with value being the new value and previous the previous one (undefined at the first application). A key that has disappeared from the merged object is applied with value null. A key of more than two code points that starts with another case of `on` (`On`, `ON` or `oN`, such as `onClick` written `OnClick`) is neither an event handler nor an attribute ([[ref:attr.runtime.event-not-attribute]]). The two-code-point keys `On`, `ON` and `oN` are ordinary attributes.

```algorithm
ApplySpreadEventHandler(el, key, value, previous)
1. Let target be EventAttributeTarget(key).
2. If target.[[Capture]] is false and IsDelegatedEventType(target.[[Type]]) is true, then
   a. Perform SetDelegatedHandler(el, target.[[Type]], value).
   b. Return unused.
3. If previous is neither undefined nor null, then
   a. If value is neither undefined nor null, return unused. (The existing listener calls the current value; see step 5.)
   b. Remove the managed listener that was added for key, and return unused.
4. If value is undefined or null, return unused.
5. Let handler be a new function that, called with this value thisArg and arguments args, returns ? Call(the current value of key in the merged object of el, thisArg, args).
6. Let options be the Record { [[Capture]]: target.[[Capture]] }.
7. Perform AddManagedListener(el, target.[[Type]], handler, options).
8. Return unused.
```

The merged object is computed, like every attribute of such an element, when the element is created and again whenever a signal read while computing it changes ([[ref:attr.spread.update]]). The values of spread event handlers are therefore the values of their expressions at the last computation, not at the time of the event.

- [[req:event.spread.handler]] A property of a spread object whose key starts with `on` MUST be used as an event handler for the event type and phase given by EventAttributeTarget(key) ([[ref:sec-eventattributetarget]]), and MUST NOT be set as an attribute.
- [[req:event.spread.delegated]] A spread event handler whose type is a delegated event type and whose key has no `capture` suffix MUST be run by event delegation ([[ref:sec-event-delegation]]); any other spread event handler MUST be run by a managed listener on the element.
- [[req:event.spread.evaluation]] The handler expression of an event attribute of an element with spread attributes, or of a `svelte:element`, MUST be evaluated together with the other attributes, when the element is created and whenever a signal it read changes; a handler expression that contains a call is therefore evaluated when the element is created, before any event.
- [[req:event.spread.update]] When the value of a spread event handler changes to another function, the new function MUST be called for subsequent events (and the previous one is no longer called). When it changes to undefined or null, or the key disappears from the merged object, no handler MUST be called for that key until a function is assigned again.
- [[req:event.spread.precedence]] When several spread properties and event attributes of one element have the same name, the one that comes last in source order MUST be the handler ([[ref:attr.spread.merge]]).
- [[req:event.spread.other-case]] A key of the merged object of more than two code points whose first two code points are `On`, `ON` or `oN` MUST be neither used as an event handler nor set as an attribute. The keys `On`, `ON` and `oN` (exactly two code points) MUST be set as attributes like any other key ([[ref:sec-attribute-runtime]]).
- [[req:event.spread.not-callable]] When the value of a spread event handler is neither undefined, null nor callable, and is not an object that has a `call` or `apply` property, dispatching the event MUST throw a TypeError from the listener, whether the handler is delegated or run by a managed listener. What happens for a non-callable object with a `call` or `apply` property is implementation-defined ([[ref:sec-annex-e-events]]).
- [[req:event.spread.passive]] A managed listener added for a spread event handler MUST NOT request `passive: true`, whatever its event type: the `passive` option is not specified, so the host's default applies. A spread event handler for `touchstart` or `touchmove` without the `capture` suffix is delegated, so it is run by the passive listener of the delegation root, except when a managed listener added with `on` runs it first ([[ref:event.attach.passive]], [[ref:sec-createdelegationroot]]).
- [[req:event.spread.this-and-arguments]] A spread event handler MUST be called with the element as the this value and the event as its only argument.

> NOTE: Step 3 tests whether previous is undefined or null. The reference implementation tests whether previous is truthy instead. When a spread event handler of a type that is not delegated changes from a falsy value that is not undefined or null (`0`, `false`, `''`) to a function, the reference therefore adds a second managed listener while the first one is still attached, and the function is called twice per event. This specification requires one call ([[ref:event.spread.update]]). Likewise, when such a handler changes from a falsy value that is not undefined or null to undefined or null, the reference does not remove the managed listener that it added for the first value; that listener reads the current value, now undefined or null, and throws a TypeError at each later event, which is reported as an exception thrown by an event listener. This specification requires that nothing is called and nothing is thrown ([[ref:event.spread.update]]). The truthiness test dates from before sveltejs/svelte#11942 (commit f57836cc0), which introduced the persistent listener and adds it when the value is neither undefined nor null but removes or reuses it only when the previous value is truthy. The two conditions do not match; no issue is known to report it.

> NOTE: `ontouchstartcapture` and `ontouchmovecapture` in a spread (or on a `svelte:element`) are therefore not passive on an element, unlike the same attributes on an element without spread attributes ([[ref:event.attach.passive]]). These event types are passive by default because they are delegated (sveltejs/svelte#13322), which a capture-phase handler is not.

Whether the runtime warning `event_handler_invalid` is emitted for spread event handlers is implementation-defined; the reference implementation does not emit it.

## Runtime semantics: server {#sec-event-spread-server}

- [[req:event.spread.server]] Server rendering MUST omit every property of a spread object whose key, ASCII-lowercased, starts with `on` and has more than two code points, whatever its value (a String value included) ([[ref:attr.server.spread]]).

> NOTE: A property whose key is exactly `on` (or `On`, `ON`, `oN`) is not omitted by this rule; when its value is not a function, server rendering serializes it as an attribute ([[ref:attr.server.spread]]). On the client, the key `on` is a spread event handler and is not set as an attribute, so a String value of the key `on` gives different attributes on the server and on the client. This holds for every property named exactly `on` of the merged object of an element with spread attributes or of a `svelte:element`, whether it comes from a spread or from an attribute `on` written on the element (`<div on="x" {...rest}>`, `<svelte:element this="div" on="x">`); on an element without spread attributes, the text attribute `on="x"` is an ordinary attribute and is set on both sides. Which of the two is intended is implementation-defined ([[ref:sec-annex-e-events]]). Likewise, an attribute written on a `svelte:element` without spread attributes whose name has more than two code points and starts with another case of `on` (`OnClick="x"`) is neither set nor used as a handler on the client ([[ref:event.spread.other-case]]); whether server rendering serializes it is implementation-defined ([[ref:sec-annex-e-events]]).
