---
id: sec-on-directive
title: The on directive and component events
---

The `on:` directive adds an event listener to an element, or a listener for **component events** to a component. Component events are dispatched by the child with a dispatcher created by `createEventDispatcher`, or forwarded from an element or another component. In runes mode, event attributes ([[ref:sec-event-attributes]]) and callback props ([[ref:sec-event-callback-props]]) replace them.

## Syntax {#sec-on-directive-syntax}

```grammar
OnDirective ::= "on:" AttributeName? _ ("=" _ AttributeValue / !["'])
```

The text matched by `AttributeName` (possibly empty) is the **directive text**. It is split at each `|`:

- the part before the first `|` is the **event type**; it may contain colons (in `on:a:b` the event type is `a:b`);
- each further part is a **modifier**, in source order.

The `AttributeValue`, if present, is the **directive value**. An `on:` directive without a value is a **forwarding directive**; otherwise the expression of its value is the **handler expression**.

- [[req:legacy.on.syntax]] An implementation MUST accept every `on:` directive matched by `OnDirective` on a regular element, a `svelte:element`, `svelte:window`, `svelte:document`, `svelte:body`, a component, or `svelte:component` and `svelte:self`, subject to the early errors below. A quoted value consisting of exactly one expression tag (`on:click="{handler}"`) has the expression of that tag as handler expression.

## Static semantics: early errors {#sec-on-directive-early-errors}

- [[req:legacy.on.early.missing-name]] It is a compile error with code `directive_missing_name` if the event type is empty (`on:`, `on:={h}`, `on:|once={h}`).
- [[req:legacy.on.early.value]] It is a compile error with code `directive_invalid_value` if the directive value contains text or more than one expression tag: an unquoted text value, an empty quoted value, a quoted value that contains anything besides one expression tag, or an unquoted value of several expression tags (`on:x={a}{b}`).
- [[req:legacy.on.early.modifier]] It is a compile error with code `event_handler_invalid_modifier` if an `on:` directive on a regular element or `svelte:element` has a modifier that is not one of `preventDefault`, `stopPropagation`, `stopImmediatePropagation`, `capture`, `once`, `passive`, `nonpassive`, `self` and `trusted`. The modifiers of `on:` directives on `svelte:window`, `svelte:document` and `svelte:body` are not validated (see [[ref:sec-on-directive-element]] for their effect).
- [[req:legacy.on.early.passive]] It is a compile error with code `event_handler_invalid_modifier_combination` if an `on:` directive on a regular element or `svelte:element` has the modifier `passive` together with `preventDefault` or `nonpassive`, in any order.
- [[req:legacy.on.early.component-modifier]] It is a compile error with code `event_handler_invalid_component_modifier` if an `on:` directive on a component, `svelte:component` or `svelte:self` has more than one modifier, or a modifier other than `once`.

The rule that a component may not use both `on:` directives and event attributes on its elements is [[ref:event.early.mixed]].

## Static semantics: warnings {#sec-on-directive-warnings}

- [[req:legacy.on.deprecated]] In runes mode, the compiler MUST emit the warning `event_directive_deprecated` for each `on:` directive on a regular element or `svelte:element`. It MUST NOT emit it for `on:` directives on components, `svelte:window`, `svelte:document` or `svelte:body`, nor in legacy mode.
- [[req:legacy.on.runes-mode]] `on:` directives MUST keep their meaning in runes mode.

## Runtime semantics: element listeners {#sec-on-directive-element}

### OnDirectiveHandler ( directive ) {#sec-ondirectivehandler}

```algorithm
OnDirectiveHandler(directive)
1. If directive is a forwarding directive, let h be a new function that, when called with this value t and argument event, performs DispatchComponentEvent(the component context of the component containing directive, event.type, event, t) ([[ref:sec-dispatchcomponentevent]]).
2. Else, let h be a new function that, when called with this value t and argument event, evaluates the handler expression (each time it is called, or once if the expression cannot change) to a value f and, if f is not undefined or null, returns ? Call(f, t, « event »).
3. Let modifiers be the modifiers of directive.
4. If modifiers contains "stopPropagation", set h to a function that calls event.stopPropagation() and then h.
5. If modifiers contains "stopImmediatePropagation", set h to a function that calls event.stopImmediatePropagation() and then h.
6. If modifiers contains "preventDefault", set h to a function that calls event.preventDefault() and then h.
7. If modifiers contains "self", set h to a function that calls h only if event.target is the this value.
8. If modifiers contains "trusted", set h to a function that calls h only if event.isTrusted is true.
9. If modifiers contains "once", set h to a function that calls h the first time it is called and does nothing afterwards.
10. Return h.
```

Each wrapper calls the wrapped function with the same this value and arguments. The wrappers are applied in this fixed order whatever the order of the modifiers in the source, so that, for example, `once` is checked first and `preventDefault` is not called when `self` rejects the event.

When an element with `on:` directives is created, after its attributes are set, each `on:` directive *d* of the element, in source order, adds a listener with AddManagedListener(element, the event type of *d*, OnDirectiveHandler(*d*), options) ([[ref:sec-addmanagedlistener]]), where options has `capture` set to true if the modifiers contain `capture`, and `passive` set to true if they contain `passive`, to false if they contain `nonpassive`, and absent otherwise (for a combination of the two, see [[ref:legacy.on.modifier.passive]]). Unlike event attributes, `on:` directives never use event delegation. For `svelte:window`, `svelte:document` and `svelte:body` the target is the window, the document or the body element ([[ref:sec-special-elements]]).

- [[req:legacy.on.element]] An `on:` directive with a handler expression on an element MUST add a listener for its event type to the element; when the event is dispatched, the handler is called with the event as its only argument and the element as this value.
- [[req:legacy.on.binding-order]] The listeners of the `on:` directives and of the bindings ([[ref:sec-bindings]]) of one element MUST be added in the source order of the directives, also when the element has actions. So, for one event type, the handler of an `on:` directive written before a binding that listens to that event type is called before the binding assigns the bound value, and the handler of one written after it is called after (`on:input` before `bind:value` sees the old value, after it the new one).
- [[req:legacy.on.multiple]] Several `on:` directives for the same event type on one element MUST all be added. For one event, the handlers of those with the `capture` modifier MUST be called before those of the others, also when the element is the target of the event ([DOM](https://dom.spec.whatwg.org/#concept-event-dispatch)); within each of the two groups they MUST be called in source order.
- [[req:legacy.on.handler-dynamic]] When the value of a handler expression changes (for example when it is legacy state that is reassigned), the next dispatch MUST call the new value. This does not apply where it is implementation-defined when the expression is read ([[ref:event.handler.reevaluated]]): an identifier of a non-reactive declaration, for example of a reassigned `let` variable of a runes-mode component or of the module script, or of a global. For an expression that contains a call, it applies to changes of the signals that the expression read.
- [[req:legacy.on.teardown-media]] The listener that an `on:` directive adds to a media element (`audio`, `video`) MUST be removed when the effect that created the element is destroyed: an event dispatched on the element afterwards does not call the handler (as for event attributes, [[ref:event.attach.teardown-media]]). Whether the handlers of `on:` directives of other elements are called for events dispatched on an element after it has been removed (for example on an element that user code retained) is implementation-defined ([[ref:sec-annex-e-legacy]]).
- [[req:legacy.on.special-elements]] An `on:` directive on `svelte:window`, `svelte:document` or `svelte:body` MUST add the listener to the window, the document or the body element, and remove it when the component is destroyed.
- [[req:legacy.on.modifier.prevent-default]] The `preventDefault` modifier MUST call `preventDefault()` on the event before the handler is called.
- [[req:legacy.on.modifier.stop-propagation]] The `stopPropagation` modifier MUST call `stopPropagation()` on the event before the handler is called.
- [[req:legacy.on.modifier.stop-immediate-propagation]] The `stopImmediatePropagation` modifier MUST call `stopImmediatePropagation()` on the event before the handler is called, so that listeners added later to the same element are not called.
- [[req:legacy.on.modifier.capture]] The `capture` modifier MUST add the listener for the capture phase.
- [[req:legacy.on.modifier.once]] The `once` modifier MUST call the handler at most once.
- [[req:legacy.on.modifier.passive]] The `passive` modifier, unless it is combined with `nonpassive`, MUST add a passive listener (`preventDefault()` has no effect in it). Only on `svelte:window`, `svelte:document` and `svelte:body` can the two be combined ([[ref:legacy.on.early.passive]]); which one applies then is implementation-defined ([[ref:sec-annex-e-legacy]]).
- [[req:legacy.on.modifier.nonpassive]] The `nonpassive` modifier, unless it is combined with `passive` ([[ref:sec-annex-e-legacy]]), MUST add a listener whose `passive` option is false, also for event types for which the user agent defaults to passive listeners.
- [[req:legacy.on.modifier.self]] The `self` modifier MUST call the handler only when the event's target is the element itself.
- [[req:legacy.on.modifier.trusted]] The `trusted` modifier MUST call the handler only when the event's `isTrusted` is true.
- [[req:legacy.on.modifier.order]] The modifiers MUST be applied in the order of OnDirectiveHandler regardless of their order in the source.
- [[req:legacy.on.modifier.duplicate]] A modifier that is given more than once MUST have the same effect as giving it once.

## Runtime semantics: component events {#sec-component-events}

The props object of a component instance carries a **listener map**: a Record from event types to Lists of functions. It is built from the `on:` directives of the component element, in source order, and from the `events` option of `mount` and `hydrate` ([[ref:sec-mount]]). It is not visible through `$$props`, `$$restProps` or `$props()`.

For each `on:` directive *d* of a component element (or `svelte:component`, `svelte:self`):

1. If *d* is a forwarding directive, the function added for the event type of *d* is one that, when called with this value *t* and argument *event*, performs DispatchComponentEvent(the component context of the component containing the element, *event*.type, *event*, *t*).
2. Otherwise, the function added evaluates the handler expression and calls its value with the event (as for elements).
3. In both cases, if the modifiers of *d* contain `once`, the function is wrapped so that it is called at most once.

### DispatchComponentEvent ( context, type, event, thisValue ) {#sec-dispatchcomponentevent}

```algorithm
DispatchComponentEvent(context, type, event, thisValue)
1. Let listeners be the List of functions of the listener map of context.[[Props]] for type, or a new empty List if there is none.
2. For each f of a copy of listeners, in order, perform ? Call(f, thisValue, « event »).
3. Return unused.
```

- [[req:legacy.on.component]] An `on:` directive with a handler expression on a component element MUST add a listener for component events of that type to the instance; it is called for the events dispatched by the child for that type, and only for those (DOM events inside the child that the child does not forward are not component events).
- [[req:legacy.on.component-once]] The `once` modifier on a component element MUST call the listener at most once, also when the directive is a forwarding directive (`on:x|once` forwards at most one event).
- [[req:legacy.on.forward]] A forwarding `on:` directive on an element MUST call, for each event of its type on the element, the component event listeners of that type of the enclosing component, with the DOM event; if there are none, it does nothing.
- [[req:legacy.on.forward-component]] A forwarding `on:` directive on a component element MUST call, for each component event of its type dispatched by the child, the component event listeners of that type of the enclosing component.
- [[req:legacy.on.mount-events]] The `events` option of `mount` and `hydrate` (a Record from event types to functions) MUST provide component event listeners of the root instance.

## createEventDispatcher ( ) {#sec-createeventdispatcher}

`createEventDispatcher` is exported by the `svelte` module. It is deprecated in favour of callback props. The steps are those on the client; for server rendering, see [[ref:legacy.dispatcher.server]].

```algorithm
createEventDispatcher()
1. Let context be CurrentComponentContext() ([[ref:sec-currentcomponentcontext]]).
2. If context is null, throw a runtime error with code lifecycle_outside_component.
3. Return a new function dispatch(type, detail, options) that performs:
   a. Let listeners be the List of functions of the listener map of context.[[Props]] for type.
   b. If listeners is absent or empty, return true.
   c. If options is undefined, let bubbles and cancelable be false. Otherwise, let o be ? ToObject(options) (this throws a TypeError when options is null); let bubbles be ? Get(o, "bubbles") and cancelable be ? Get(o, "cancelable"), each replaced by false if it is undefined.
   d. Let event be a new CustomEvent of type type with detail detail (null if detail is undefined, as the [CustomEvent constructor](https://dom.spec.whatwg.org/#interface-customevent) converts it), and bubbles and cancelable set accordingly.
   e. For each f of a copy of listeners, in order, perform ? Call(f, context.[[Exports]], « event »).
   f. Return true if event.defaultPrevented is false, and false otherwise.
```

The this value with which step 3.e calls the listeners, and with which `bubble` of [[ref:legacy.api.create-bubbler]] calls them, is the exports object of the instance once its initialization has finished, when the component has instance exports. During the initialization, and for a component without instance exports, it is implementation-defined ([[ref:sec-annex-e-legacy]]): the reference implementation passes null, where step 3.e gives undefined and, after the initialization, an object without properties.

- [[req:legacy.dispatcher.dispatch]] Calling a dispatcher MUST call each component event listener of the instance for the given type, in order, with a `CustomEvent` whose `type` is the type and whose `detail` is the given detail (null if it is undefined or absent); by default the event does not bubble and is not cancelable.
- [[req:legacy.dispatcher.result]] A dispatcher MUST return false if the event is cancelable (`{ cancelable: true }`) and a listener called `preventDefault()`, and true otherwise, including when there is no listener.
- [[req:legacy.dispatcher.options]] The options argument of a dispatcher MUST be read only when the event type has listeners, as in step 3c: `null` options then throw a TypeError before any listener is called, and options that are not objects but not `null` or `undefined` (for example a number) give an event that does not bubble and is not cancelable. When listeners for the event type were added with `$on` and all of them were removed again ([[ref:legacy.api.v4.on]]), it is implementation-defined whether the options are read ([[ref:sec-annex-e-legacy]]).
- [[req:legacy.dispatcher.outside]] `createEventDispatcher` called on the client when there is no current component context MUST throw a runtime error with code `lifecycle_outside_component`.
- [[req:legacy.dispatcher.server]] During server rendering, `createEventDispatcher` MUST return a function that does nothing, also when there is no current component context.

`createEventDispatcher` may be called in components in either mode; a component in runes mode that dispatches events can be listened to with `on:` by its parent.
