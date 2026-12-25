---
id: sec-svelte-window
title: The svelte:window element
---

The `<svelte:window>` element adds event listeners, bindings, actions and attachments to the global `window` object for as long as the component instance that contains it exists. It is a root-only, childless special element ([[ref:sec-special-elements-syntax]]).

```svelte
<svelte:window onkeydown={handleKeydown} bind:scrollY={y} />
```

## Static semantics: early errors {#sec-svelte-window-early-errors}

The placement, uniqueness and content rules are those of [[ref:sec-special-elements-early-errors]].

- [[req:svelte-window.attributes]] It is a compile error with code `illegal_element_attribute` if a `svelte:window` element has a spread attribute, or an attribute that is not an event attribute (IsEventAttribute, [[ref:sec-iseventattribute]], is false): an attribute whose name does not start with `on`, or whose value is not a single expression (no value, a text value, or a value with several chunks).
- [[req:svelte-window.event-attributes-allowed]] Event attributes (`onkeydown={handler}`, `onkeydown="{handler}"`, `{onkeydown}`, including names with the `capture` suffix and the name `on`) MUST be accepted on `svelte:window`.
- [[req:svelte-window.directives-allowed]] The directives `bind:` (subject to the binding rules of [[ref:sec-bindings]]), `use:` ([[ref:sec-use-directive]]), attachments (`{@attach ...}`, [[ref:sec-attach-tag]]) and the legacy `on:` directive ([[ref:sec-annex-b-legacy]]) MUST be accepted on `svelte:window`.

The bindings that are valid on `svelte:window` are `innerWidth`, `innerHeight`, `outerWidth`, `outerHeight`, `scrollX`, `scrollY`, `online` and `devicePixelRatio`, together with the bindings that are valid on every element target, such as `bind:this` ([[ref:sec-bindings]]). Other bindings are rejected by the rules of [[ref:sec-bindings]] (`bind_invalid_target`, `bind_invalid_name`). A `let:` directive is rejected with `let_directive_invalid_placement` ([[ref:sec-annex-b-legacy]]).

> NOTE: The reference implementation also accepts `class:`, `style:`, `transition:`, `in:`, `out:` and `animate:` directives on `svelte:window`, `svelte:document` and `svelte:body`. `class:` and `style:` directives have no effect; the effect of the other directives on these elements is implementation-defined (Annex E).

- [[req:svelte-window.class-directive-ignored]] A `class:` or `style:` directive on `svelte:window`, `svelte:document` or `svelte:body` MUST be accepted and MUST have no observable effect.

## Static semantics: warnings {#sec-svelte-window-warnings}

The warning `attribute_global_event_reference` applies to the event attributes of `svelte:window` as to those of regular elements ([[ref:event.warn.global-reference]]).

## Runtime semantics: client {#sec-svelte-window-client}

### InstantiateWindowElement ( element ) {#sec-instantiatewindowelement}

InstantiateWindowElement is performed, in template order, when the fragment that contains element (the root fragment of a component) is instantiated. It creates no DOM node.

```algorithm
InstantiateWindowElement(element)
1. Let target be the global `window` object.
2. For each event attribute attr of element, in source order, do
   a. Let t be EventAttributeTarget(the name of attr) ([[ref:sec-eventattributetarget]]).
   b. Let options be the Record { [[Capture]]: t.[[Capture]] }. If IsPassiveEventType(t.[[Type]]) is true, set options.[[Passive]] to true.
   c. Perform AddManagedListener(target, t.[[Type]], CreateHandlerFunction(attr), options) ([[ref:sec-addmanagedlistener]]).
3. For each `bind:` directive b of element whose name is not `this`, perform CreateWindowBinding(b.[[Name]], b).
4. Apply the `use:` directives, attach tags, `bind:this` directive and legacy `on:` directives of element with target as their node, as for a regular element: the `use:` directives, attach tags and `bind:this` directive in source order ([[ref:sec-use-directive]], [[ref:sec-attach-tag]], [[ref:sec-bindthis]], [[ref:sec-annex-b-legacy]]).
5. When the effect of the enclosing component instance is destroyed, every listener added by the previous steps is removed.
6. Return unused.
```

- [[req:svelte-window.event]] An event attribute of `svelte:window` MUST add a listener for its event type to the `window` object (never delegated, [[ref:sec-event-special-elements]]): dispatching that event on `window` calls the handler with the event.
- [[req:svelte-window.event.current-handler]] The handler called MUST be the current value of the handler expression when the event is dispatched ([[ref:sec-createhandlerfunction]]); when the value is nullish, the event is ignored.
- [[req:svelte-window.event.capture]] An event attribute of `svelte:window` with the `capture` suffix MUST listen in the capture phase: the handler runs before listeners of descendants of `window` for the same event.
- [[req:svelte-window.event.teardown]] When the component instance that contains a `svelte:window` element is destroyed, its listeners MUST be removed: a later event on `window` does not call the handlers.
- [[req:svelte-window.action]] A `use:` action or an attachment on `svelte:window` MUST be called with the `window` object as its node, and its destroy function or cleanup MUST be called when the component instance is destroyed. Actions, attachments and `bind:this` are applied in source order: in `<svelte:window use:act={w} bind:this={w} />` the first call of `act` receives the value that `w` had before the binding.

### CreateWindowBinding ( name, binding ) {#sec-createwindowbinding}

Every binding of `svelte:window` except `this`, `scrollX` and `scrollY` is a **read-only binding**: it writes values from `window` to the bound expression and never writes the bound expression's value to `window`.

| Binding | Value | Updated on |
|---|---|---|
| `innerWidth`, `innerHeight`, `outerWidth`, `outerHeight` | the property of `window` with the same name | `resize` events on `window` |
| `devicePixelRatio` | `window.devicePixelRatio` | `resize` events on `window` |
| `online` | `navigator.onLine` | `online` and `offline` events on `window` |
| `scrollX`, `scrollY` | `window.scrollX`, `window.scrollY` | `scroll` events on `window` |

```algorithm
CreateWindowBinding(name, binding)
1. Assert: name is not `this` (step 4 of [[ref:sec-instantiatewindowelement]] applies `bind:this`).
2. Let read be a function that returns the value given by the table above for name.
3. Let update be a function that, with ActiveReaction and ActiveEffect set to null, assigns read() to the bound expression of binding ([[ref:sec-bindings]]).
4. If name is neither `scrollX` nor `scrollY`, then
   a. Call update() now.
   b. Add update as a listener on `window` for each event type of the table row of name.
   c. Return unused.
5. Add update as a listener on `window` for `scroll` events.
6. Create an effect (kind `user`) that calls update() once, when it first runs.
7. Create an effect (kind `render`) that reads the bound expression of binding; whenever it runs again (not on its first run) and the value v that it read is neither undefined nor null, it scrolls the window: `window.scrollTo(v, window.scrollY)` for `scrollX`, `window.scrollTo(window.scrollX, v)` for `scrollY`.
8. Return unused.
```

Every listener added by CreateWindowBinding is removed when the component instance is destroyed. An implementation may omit the scroll of step 7 while it considers the window to be scrolling, within the limits of [[ref:svelte-window.bind.scroll-write]].

- [[req:svelte-window.bind.inner-width]] `bind:innerWidth` MUST set the bound expression to `window.innerWidth` when the element is instantiated and again after every `resize` event dispatched on `window`.
- [[req:svelte-window.bind.inner-height]] `bind:innerHeight` MUST behave as `bind:innerWidth`, with `window.innerHeight`.
- [[req:svelte-window.bind.outer-width]] `bind:outerWidth` MUST behave as `bind:innerWidth`, with `window.outerWidth`.
- [[req:svelte-window.bind.outer-height]] `bind:outerHeight` MUST behave as `bind:innerWidth`, with `window.outerHeight`.
- [[req:svelte-window.bind.device-pixel-ratio]] `bind:devicePixelRatio` MUST set the bound expression to `window.devicePixelRatio` when the element is instantiated and after every `resize` event on `window`.

> NOTE: A change of `window.devicePixelRatio`, for example when the window moves to another screen or the page is zoomed, does not always fire `resize`, so the bound value can be stale; the binding was added with `resize` as its only event (sveltejs/svelte#8285, closed). `devicePixelRatio` of `svelte/reactivity/window` ([[ref:sec-stdlib-reactivity]]) uses a media query on the resolution instead. Found by the Lean model of [[ref:sec-annex-d-render-rows-1112-thr-covers]]; it was observed only with a device emulation of Chromium, and the conformance harness cannot test it.
- [[req:svelte-window.bind.online]] `bind:online` MUST set the bound expression to `navigator.onLine` when the element is instantiated and after every `online` or `offline` event on `window`.
- [[req:svelte-window.bind.readonly]] Assigning to the expression bound by a read-only binding MUST NOT change the corresponding property of `window` or `navigator`, and MUST NOT throw.
- [[req:svelte-window.bind.scroll-initial]] `bind:scrollX` and `bind:scrollY` MUST set the bound expression to `window.scrollX` (respectively `window.scrollY`) when the effects of the component first run, overwriting its initial value, and MUST NOT scroll the window to the initial value of the bound expression.
- [[req:svelte-window.bind.scroll-event]] After a `scroll` event on `window`, the expression bound by `bind:scrollX` (respectively `bind:scrollY`) MUST be set to the current `window.scrollX` (respectively `window.scrollY`).
- [[req:svelte-window.bind.scroll-write]] When the value of the expression bound by `bind:scrollY` changes after instantiation to a value that is neither undefined nor null, the implementation MUST call `scrollTo` on the window with the current `scrollX` and the new value; for `bind:scrollX`, with the new value and the current `scrollY`. A change to undefined or null MUST NOT scroll. An implementation MAY ignore a change made while it considers the window to be scrolling (see the NOTE below), but a change made when at least 500 milliseconds have passed since the last `scroll` event on `window`, since the initial read and since the last scroll that the binding performed MUST NOT be ignored.
- [[req:svelte-window.bind.teardown]] After the component instance is destroyed, events on `window` MUST NOT update the bound expressions any more.

> NOTE: To avoid feedback loops, the reference implementation ignores changes of a bound scroll value while it considers the window to be scrolling: for 100 milliseconds after each `scroll` event, after the initial read, and after each scroll it performs. Which changes are ignored in this way is implementation-defined (Annex E), within the 500 millisecond bound of [[ref:svelte-window.bind.scroll-write]]; the conformance tests change the value only after that bound has elapsed.

## Runtime semantics: server {#sec-svelte-window-server}

- [[req:svelte-window.server]] Server rendering MUST output nothing for `svelte:window` and MUST NOT evaluate the expressions of its attributes and directives; bound expressions keep the values they have during server rendering.

## Runtime semantics: hydration {#sec-svelte-window-hydration}

Hydration performs InstantiateWindowElement as on the client. Since the server rendered nothing for the element, no server-rendered node is claimed.

- [[req:svelte-window.hydrate]] After hydration, the listeners and bindings of `svelte:window` MUST behave as after a client-side mount; content that depends on a bound value MUST be updated to the value read from `window`, even if it differs from the value used during server rendering.
