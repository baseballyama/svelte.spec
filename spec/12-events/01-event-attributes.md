---
id: sec-event-attributes
title: Event attributes
---

## Syntax {#sec-event-attributes-syntax}

Event attributes have no syntax of their own: they are `Attribute`s ([[ref:sec-attributes-syntax]]), including the shorthand form `{onclick}`, which is an attribute named `onclick` whose value is the expression `onclick`.

```svelte
<button onclick={() => count++}>add</button>
<button {onclick}>add</button>
<div onclickcapture={log} onmyevent={(e) => console.log(e.detail)}></div>
```

An attribute has an **expression value** when its value is a single expression and nothing else: either the unquoted form `name={expression}` (or the shorthand), or a quoted value (with double or single quotation marks) that consists of exactly one `AttributeValueExpression` and no text, such as `name="{expression}"` or `name='{expression}'`. White space around the expression inside the quotation marks is text: `name=" {expression} "` does not have an expression value. The **handler expression** of an attribute with an expression value is that expression.

## Static semantics {#sec-event-attributes-static-semantics}

### IsEventAttribute ( attribute ) {#sec-iseventattribute}

```algorithm
IsEventAttribute(attribute)
1. If the name of attribute does not start with the two code points `on` (case-sensitively), return false.
2. If attribute does not have an expression value, return false.
3. Return true.
```

An **event attribute** is an attribute of a regular element ([[ref:sec-element-classification]]), of a `svelte:element`, or of `svelte:window`, `svelte:document` or `svelte:body`, for which IsEventAttribute returns true. Attributes of components are never event attributes; they are props ([[ref:sec-event-callback-props]]).

- [[req:event.attr.case-sensitive]] The `on` prefix is matched case-sensitively. An attribute whose name starts with `On`, `ON` or `oN` is not an event attribute; it is subject to the rules of ordinary attributes ([[ref:sec-attribute-runtime]]).
- [[req:event.attr.quoted]] An attribute whose quoted value consists of exactly one expression (`onclick="{handler}"`) MUST be treated exactly like the unquoted form `onclick={handler}`, apart from the warning `attribute_quoted` that the quoted form causes on a custom element in runes mode ([[ref:attr.warning.quoted]]).
- [[req:event.attr.shorthand]] The shorthand attribute `{onclick}` is an event attribute named `onclick` whose handler expression is the identifier `onclick`.

### EventAttributeTarget ( name ) {#sec-eventattributetarget}

The event type and phase that an event attribute listens to are derived from its name:

```algorithm
EventAttributeTarget(name)
1. Let type be the substring of name after its first two code points.
2. If type ends with `capture` and type is neither `gotpointercapture` nor `lostpointercapture`, then
   a. Return the Record { [[Type]]: the substring of type before its last seven code points, [[Capture]]: true }.
3. Return the Record { [[Type]]: type, [[Capture]]: false }.
```

- [[req:event.attr.type]] An event attribute MUST listen to events whose `type` is exactly the [[Type]] of EventAttributeTarget(name): the remainder of the name is neither lower-cased nor otherwise transformed. `onclick` listens to `click`; `onClick` listens to `Click`, which is a different type; `onmy-event` listens to `my-event`.
- [[req:event.attr.capture]] When [[Capture]] is true, the handler MUST be called during the capture phase of the event (as a listener added with `capture: true`); otherwise it is called during the target and bubble phases.
- [[req:event.attr.pointer-capture]] The names `ongotpointercapture` and `onlostpointercapture` MUST listen to the `gotpointercapture` and `lostpointercapture` events in the bubble phase. `ongotpointercapturecapture` listens to `gotpointercapture` in the capture phase.
- [[req:event.attr.empty-type]] The attribute named `on` listens to events whose type is the empty String, and `oncapture` listens to them in the capture phase.

### IsDelegatedEventType ( type ) {#sec-isdelegatedeventtype}

The **delegated event types** are `beforeinput`, `click`, `change`, `dblclick`, `contextmenu`, `focusin`, `focusout`, `input`, `keydown`, `keyup`, `mousedown`, `mousemove`, `mouseout`, `mouseover`, `mouseup`, `pointerdown`, `pointermove`, `pointerout`, `pointerover`, `pointerup`, `touchend`, `touchmove` and `touchstart`. IsDelegatedEventType(type) returns true if and only if type is one of them (case-sensitively).

### IsPassiveEventType ( type ) {#sec-ispassiveeventtype}

IsPassiveEventType(type) returns true if and only if type is `touchstart` or `touchmove`.

## Static semantics: early errors {#sec-event-attributes-early-errors}

- [[req:event.early.invalid-handler]] It is a compile error with code `attribute_invalid_event_handler` if an attribute of a regular element or of a `svelte:element` has a name that starts with `on` (case-sensitively) and has more than two code points, and the attribute does not have an expression value: it has no value (`onclick`), a text value (`onclick="handler()"`, including the empty value `onclick=""`), or a value that mixes text and expressions or has several expressions (`onclick="a{b}"`, and in legacy mode `onclick={a}{b}`).

In runes mode, the errors of [[ref:attr.unquoted-sequence]] and [[ref:attr.sequence-expression]] are checked first: `onclick={a}{b}` is rejected with `attribute_unquoted_sequence`, and `onclick={a, b}` with `attribute_invalid_sequence_expression`. In legacy mode, `onclick={a, b}` is an event attribute whose handler expression is the sequence expression.

The early error does not apply to an attribute named exactly `on`, to a name with another case of the prefix (`ONCLICK="..."`), or to attributes of components. On `svelte:window`, `svelte:document` and `svelte:body`, an attribute that is not an event attribute is rejected by the rules of [[ref:sec-special-elements]]. Two event attributes with the same name on one element are rejected with `attribute_duplicate` ([[ref:sec-attributes-early-errors]]).

- [[req:event.early.mixed]] It is a compile error with code `mixed_event_handler_syntaxes` if a component contains both an event attribute (an attribute for which IsEventAttribute is true, including one named exactly `on`) on a regular element or `svelte:element`, and an `on:` directive (Annex B) on a regular element or `svelte:element`. The two need not be on the same element. This applies in runes mode and in legacy mode. Event attributes and `on:` directives on components, and on `svelte:window`, `svelte:document` and `svelte:body`, are not counted.

## Static semantics: warnings {#sec-event-attributes-warnings}

- [[req:event.warn.global-reference]] Emit a compile warning with code `attribute_global_event_reference` if an event attribute of `svelte:window`, `svelte:document` or `svelte:body`, or an event attribute whose name has more than two code points of a regular element or a `svelte:element`, has a handler expression that is an identifier (possibly parenthesized) equal to the attribute's name, and that identifier does not resolve to a declaration of the component ([[ref:sec-scopes]]) in the scope of the attribute. Declarations introduced by template constructs (the item and index of an each block, snippet parameters, `{@const}` tags, `let:` directives) and declarations of the module script count as declarations of the component. Such an identifier refers to a global variable (for example `window.onclick`), which is rarely intended. The shorthand `{onclick}` with no `onclick` declaration is the common case. The warning is not emitted for attributes of components, nor for the attribute named exactly `on` of a regular element or a `svelte:element` (`<div {on}>`).

## Runtime semantics: client {#sec-event-attributes-client}

### Handler functions {#sec-event-handler-functions}

The **handler function** of an event attribute is the function that the runtime calls when a matching event is dispatched. It is created once, when the event attribute is attached, by CreateHandlerFunction. This sub-clause applies to event attributes of regular elements without spread attributes and of `svelte:window`, `svelte:document` and `svelte:body`; event attributes of elements with spread attributes and of `svelte:element` are evaluated as specified in [[ref:sec-event-spread]].

#### CreateHandlerFunction ( attribute ) {#sec-createhandlerfunction}

```algorithm
CreateHandlerFunction(attribute)
1. Let e be the handler expression of attribute.
2. If e is an ArrowFunction or a FunctionExpression (possibly parenthesized), return ! Evaluate(e). An ArrowFunction evaluates to an arrow function, whose this value and `arguments` are those of the enclosing code, in every compilation mode.
3. If e contains, outside any nested function, a call expression, a tagged template or a spread element, and the implementation memoizes it (implementation-defined, [[ref:sec-annex-e-events]]), then
   a. Let memo be CreateDerived(a function that returns ? Evaluate(e)).
   b. Let read be a function that returns ? Get(memo).
4. Else, let read be a function that returns ? Evaluate(e).
5. Return a new function F that, when called with this value thisArg and arguments args, performs:
   a. Let completion be read().
   b. If the component is compiled in dev mode, then
      i. Let value be the value of completion, or undefined if it is a throw completion.
      ii. If IsCallable(value) is false, and (completion is a throw completion, or value is neither undefined nor null, or e has side effects), emit a runtime warning with code `event_handler_invalid`.
   c. Let value be ? completion.
   d. If value is undefined or null, return undefined.
   e. Return ? Call(value, thisArg, args).
```

An expression **has side effects**, for step 5.b, if it is a call expression, a `new` expression, an assignment expression or an update expression, or a sequence expression one of whose elements has side effects.

- [[req:event.handler.function]] When the handler expression is a function expression or an arrow function, the handler function MUST be that function, created once when the element is created.
- [[req:event.handler.arrow-lexical]] An arrow function that is the handler expression, or that is nested in the handler expression outside any other kind of function, MUST keep its lexical this value (undefined at the top level of a component's instance script and template), in production and in dev mode: the element is not passed as the this value to an arrow function, whether the handler is `() => f(this)` or `enabled ? () => f(this) : null`.

> NOTE: In dev mode, the reference implementation rewrites an arrow function used as the handler expression of an event attribute of a regular element (without spread attributes), `svelte:window`, `svelte:document` or `svelte:body` into a named function expression, for debugging. The handler then sees the element as its this value, and the event arguments as `arguments`, in dev mode only. This specification requires the lexical this value in every mode ([[ref:event.handler.arrow-lexical]]). The rewrite was introduced by sveltejs/svelte#17703 (commit 220b526d3) with the comment "create a named function for better debugging"; svelte 5.51.0 and earlier pass the arrow function unchanged. The same rewrite also dropped `async` from the arrow function, which was reported and fixed as a bug (sveltejs/svelte#17709, sveltejs/svelte#17710).

> NOTE: When the handler expression is not itself a function and is not memoized, the reference implementation evaluates it inside a generated wrapper function whose this value is the element, so an arrow function nested in it (`onping={s ? () => f(this) : null}`) sees the element, in production and in dev mode. In a memoized expression (`onping={id(() => f(this))}`) it sees undefined, as required here. This is a defect (Annex F); the tests `12-events/handler-arrow-lexical-nested-prod` and `12-events/handler-arrow-lexical-nested-dev` are expected failures.

- [[req:event.handler.reevaluated]] For an element without spread attributes, when the handler expression is not a function expression or arrow function and contains no call, tagged template or spread element, it MUST be evaluated anew each time the handler function is called, so that the current value is used: for example `onclick={handlers.current}`, a `$state` variable that is reassigned, a prop (with or without a default value), a `$derived`, a store subscription (`$store`), a variable of a legacy-mode component that is reassigned (which is state, Annex B), or an identifier declared after a top-level `await` of the instance script when the `experimental.async` option is set ([[ref:sec-async]]), calls the function that the expression refers to when the event is dispatched. This requirement does not apply to a handler expression that is an identifier resolving to a non-reactive declaration of the component that is not an import (for example a reassigned `let` of a runes-mode component, or a function), nor to an identifier that resolves to no declaration of the component (a global): when such an identifier is read is implementation-defined ([[ref:sec-annex-e-events]]).
- [[req:event.handler.imports]] A handler expression that is an identifier imported from another module MUST be read when the event is dispatched (a live binding that the exporting module reassigns calls the new function).
- [[req:event.handler.memoized]] When the handler expression of an element without spread attributes contains a call (outside nested functions), it MUST NOT be evaluated when the element is created; it is first evaluated when the event is first dispatched, and the value used for a dispatch MUST be the value of the expression for the current values of the signals it reads. `onclick={makeHandler(id)}` calls `makeHandler` at the first click, and calls the function returned for the new `id` at the first click after `id` changed. The exception is an evaluation that throws because it reads a derived that is itself being evaluated ([[ref:derived.self-reference]]), which happens when the evaluation of that derived dispatches the event: whether later dispatches throw the same exception, until a signal read by the expression changes, or evaluate the expression again is implementation-defined (Annex E). Whether the expression is evaluated again at every dispatch, or memoized as a derived ([[ref:sec-createderived]]) as step 3 does, is implementation-defined.
- [[req:event.handler.nullish]] When the value of the handler expression is undefined or null, dispatching the event MUST do nothing for that attribute, without error and (when the expression has no side effects) without warning.
- [[req:event.handler.not-callable]] When the value of the handler expression is neither undefined, null nor callable, and is not an object that has a `call` or `apply` property, dispatching the event MUST throw a TypeError from the handler function (reported as an exception thrown by an event listener). A primitive value (a String, a number, a Boolean) always throws. What happens for a non-callable object with a `call` or `apply` property is implementation-defined ([[ref:sec-annex-e-events]]).
- [[req:event.handler.this-and-arguments]] The handler value MUST be called with the element that has the event attribute as the this value, and with the event as its only argument.
- [[req:event.handler.untracked]] A handler function MUST be called with ActiveReaction and ActiveEffect set to null ([[ref:sec-reactivity-agent-state]]), and they are restored afterwards. Signals read by a handler are therefore never dependencies of a reaction, even when the event is dispatched synchronously from inside an effect, a derived or a template expression.
- [[req:event.handler.dev-warning]] In dev mode, the runtime warning `event_handler_invalid` MUST be emitted each time a handler function is called and the value of its handler expression is not callable, when that value is neither undefined nor null, or the evaluation threw (in which case the exception is rethrown after the warning), or the handler expression has side effects (for example `onclick={doSomething()}` where the call returns undefined). In production mode the warning is not emitted.

> NOTE: The warning catches the common mistakes `onclick={handler()}` (the handler is called during evaluation instead of being passed) and `onclick={count++}`.

### Attaching event attributes {#sec-attaching-event-attributes}

#### AttachEventAttribute ( el, attribute ) {#sec-attacheventattribute}

```algorithm
AttachEventAttribute(el, attribute)
1. Let target be EventAttributeTarget(the name of attribute).
2. Let handler be CreateHandlerFunction(attribute).
3. If attribute belongs to a regular element, target.[[Capture]] is false, and IsDelegatedEventType(target.[[Type]]) is true, then
   a. Perform SetDelegatedHandler(el, target.[[Type]], handler) ([[ref:sec-setdelegatedhandler]]).
4. Else,
   a. Let options be the Record { [[Capture]]: target.[[Capture]] }.
   b. If IsPassiveEventType(target.[[Type]]) is true, set options.[[Passive]] to true.
   c. Perform AddManagedListener(el, target.[[Type]], handler, options) ([[ref:sec-addmanagedlistener]]).
5. Return unused.
```

When a regular element without spread attributes is created, AttachEventAttribute is performed for each of its event attributes, in source order, after the element's other attributes have first been applied ([[ref:sec-attribute-runtime-client]]). Elements with spread attributes handle event attributes as specified in [[ref:sec-event-spread]].

- [[req:event.attach.delegated]] An event attribute of a regular element whose event type is a delegated event type and whose name has no `capture` suffix MUST be handled by event delegation ([[ref:sec-event-delegation]]).
- [[req:event.attach.direct]] Any other event attribute of a regular element (a type that is not a delegated event type, or a name with the `capture` suffix) MUST be handled by a managed listener added to the element itself ([[ref:sec-addmanagedlistener]]).
- [[req:event.attach.passive]] The listener that runs the handler of an event attribute of a regular element without spread attributes, of `svelte:window`, of `svelte:document` or of `svelte:body`, whose event type is `touchstart` or `touchmove`, MUST be passive: for a managed listener, `passive: true` is requested; for a delegated handler, the delegation root listens with `passive: true` ([[ref:sec-createdelegationroot]]). For other event types the `passive` option of a managed listener is not specified, so the host's default applies, and the delegation root listens with `passive: false`, which is also the default of the DOM for these types. A delegated handler that a managed listener added with `on` ([[ref:sec-svelte-events]]) runs first ([[ref:event.delegate.managed-boundary]]) is excepted: it runs under the options of that listener, so `preventDefault()` in it has an effect unless that listener is passive.
- [[req:event.attach.custom-event]] An event attribute whose type is not an event type known to the host (for example `onmyevent` or `onfoo-bar`) MUST listen to events of that type, including events created by user code with `new Event(type)` or `new CustomEvent(type)`.
- [[req:event.attach.before-actions]] The handlers of an element's event attributes MUST be attached before the `use:` actions ([[ref:sec-use-directive]]) and attachments ([[ref:sec-attach-tag]]) of the element run, so that an event dispatched by an action or attachment during its setup reaches them (except an event that does not bubble when the handler is delegated, [[ref:event.delegate.bubbles-only]]).
- [[req:event.attach.after-bindings]] For each event type, the handler of an event attribute whose name has no `capture` suffix MUST be called after the listeners of the bindings ([[ref:sec-bindings]]) of the same regular element or `svelte:element` for that event type, so that a handler observes the state already updated by the binding (`oninput` runs after `bind:value` has written the bound state).
- [[req:event.attach.timing]] After the element has been created and the next Flush ([[ref:sec-flush]]) has completed, events dispatched on the element MUST reach its event attributes' handlers, except an event that does not bubble when the handler is delegated ([[ref:event.delegate.bubbles-only]]) and an event whose propagation is stopped before it reaches the handler.

[[ref:event.attach.after-bindings]] does not cover the special elements: for `svelte:window` and `svelte:document`, the listeners of the event attributes are added before those of the bindings ([[ref:sec-instantiatewindowelement]], [[ref:sec-instantiatedocumentelement]]). With `<svelte:window bind:innerWidth={w} onresize={() => log(w)} />`, the handler sees the value of `w` from before the event.

> NOTE: For event types that are not delegated, the reference implementation adds the listener of an event attribute to the element before the listener of a binding of the same element, so the handler runs before the binding updates its state (for example `ontoggle` together with `bind:open` on a `details` element). This contradicts the documented guarantee that event attributes "always fire after events from bindings", which the reference meets only for delegated event types. The order was made to hold for spread attributes by sveltejs/svelte#11230 (commit 7edba2558) and lost for non-delegated types by sveltejs/svelte#14387 (commit dd9abea2a), whose review states that it "already did not work" for non-delegated types without spread attributes and accepts the limitation, to be revisited if it causes problems. It is reported in sveltejs/svelte#17305 (open), with a proposed fix in sveltejs/svelte#18870 (open). This specification requires the documented order ([[ref:event.attach.after-bindings]]) for all event types.

### Updates and teardown {#sec-event-attributes-updates}

The handler function of an event attribute is created once; changes of the handler expression's value take effect through re-evaluation (see [[ref:event.handler.reevaluated]]), not by replacing listeners.

- [[req:event.attach.teardown-media]] The managed listeners that the event attributes of a media element (`audio`, `video`) add, including the handlers of its spread attributes ([[ref:sec-event-spread]]), those that a later update adds and those of a media element created by `svelte:element`, MUST be removed when the effect that created the element is destroyed: an event dispatched on the element afterwards does not call the handler. The same holds for `svelte:window`, `svelte:document` and `svelte:body` ([[ref:sec-special-elements]]).

> NOTE: The reference implementation removes these listeners only for a regular element without spread attributes. This is a defect ([[ref:sec-annex-f-teardown-media-spread]]); the test `12-events/teardown-media-spread` is an expected failure.

Whether the handlers of other elements are called for events dispatched on the element after the element has been removed (for example on an element that user code retained and dispatches events on) is implementation-defined.

## Runtime semantics: server {#sec-event-attributes-server}

- [[req:event.server.omitted]] Server rendering MUST NOT serialize event attributes, and MUST NOT evaluate their handler expressions. The only attributes that server rendering adds for events are those of [[ref:sec-event-replay]].

> NOTE: The reference implementation evaluates the handler expressions of an `option` element, and of a `select` element with a `value` or `defaultValue` attribute, `bind:value` or a spread attribute, during server rendering. This is a defect ([[ref:sec-annex-f-event-select-server]]); the test `12-events/server-omits-event-attributes-select-option` is an expected failure.
