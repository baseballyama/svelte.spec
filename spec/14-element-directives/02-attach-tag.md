---
id: sec-attach-tag
title: The attach tag (attachments)
---

An **attachment** is a function that is called with an element, inside an effect, when the element is mounted, and that may return a cleanup function. It is applied with an attach tag `{@attach expression}` in the start tag of an element. On a component, an attach tag creates a property of the component's props whose key is an **attachment key**; an attachment key in an object spread onto an element applies the attachment to that element.

## Syntax {#sec-attach-tag-syntax}

```grammar
AttachTag ::= "{" _ "@attach" __ @Expression _ "}"
```

The **attachment expression** of an attach tag is the `@Expression` match.

- [[req:attach.syntax]] An implementation MUST accept every attach tag matched by `AttachTag` in the start tag of a regular element, a `<svelte:element>`, a component (including `<svelte:component>`), `<svelte:window>`, `<svelte:document>` or `<svelte:body>`, subject to the early errors below. White space (including line terminators) is allowed after `{`, around the expression, and before `}`.
- [[req:attach.whitespace]] It is a syntax error (compile error `expected_whitespace`) if `@attach` is not followed by white space (as in `{@attach(fn)}` or `{@attach}`). An attach tag cannot directly follow an unquoted attribute value: in `<p a={x}{@attach fn}>` and `<p a={x}{@attach(fn)}>`, `{@attach` starts an expression chunk of that value, and the compile error is `tag_invalid_placement` ([[ref:attr.value.block]]).
- [[req:attach.fragment]] It is a syntax error (compile error `expected_tag`) if a tag starting with `{@attach` appears as a node of a fragment rather than in a start tag ([[ref:sec-template-tags]]).

An attach tag can appear anywhere among the attributes and directives of a start tag ([[ref:sec-attributes]]). A start tag may contain several attach tags, including several with the same expression.

## Static semantics: early errors {#sec-attach-tag-early-errors}

- [[req:attach.component.sequence]] It is a compile error with code `attribute_invalid_sequence_expression` if the attachment expression of an attach tag on a component (including `<svelte:component>` and `<svelte:self>`) is an unparenthesized sequence expression. This applies in runes mode and in legacy mode. A parenthesized sequence expression is allowed.
- [[req:attach.element.sequence]] On an element, the attachment expression MAY be an unparenthesized sequence expression; its value is the value of the sequence expression.
- [[req:attach.await]] It is a compile error with code `illegal_await_expression` if the attachment expression contains an `await` expression that is not inside a nested function, on an element or on a component. (Without the `experimental.async` compile option such an expression is already rejected with `experimental_async`, [[ref:sec-async-enabling]].)

Whether attach tags are allowed on other special elements is specified by [[ref:sec-special-elements]].

## Runtime semantics: client {#sec-attach-tag-runtime}

The attach tags of an element are applied, together with its `use:` directives, as specified by [[ref:sec-element-directive-ordering]].

### ApplyAttachment ( el, getAttachment ) {#sec-applyattachment}

getAttachment is a closure with no parameters that returns the current attachment; for an attach tag on an element it evaluates the attachment expression.

```algorithm
ApplyAttachment(el, getAttachment)
1. Let current be undefined.
2. Let child be null.
3. Perform CreateEffect(block, attachmentFn), where attachmentFn is a closure with no parameters that performs the following steps when called:
   a. Let fn be ? getAttachment().
   b. If IsStrictlyEqual(fn, current) is true, return undefined.
   c. Set current to fn.
   d. If child is not null, perform ? DestroyEffect(child) and set child to null. Then, if the effect of step 3 has been destroyed (an error boundary that handled an exception of the cleanup destroyed the element), return undefined.
   e. If ToBoolean(fn) is true, then
      i. Set child to CreateEffect(branch, a closure with no parameters that performs CreateEffect(user, runFn)), where runFn is a closure with no parameters that performs the following steps when called:
         1. Return ? Call(fn, undefined, « el »).
   f. Return undefined.
4. Return unused.
```

The `block` effect of step 3 tracks the signals read while evaluating the attachment expression, and re-runs when one of them changes. The `user` effect of step 3.e.i tracks the signals read synchronously by the attachment itself; when one of them changes it re-runs, which first runs its teardown (the function returned by the previous call, if it is callable, [[ref:sec-runeffect]]). Destroying the host element destroys these effects, which runs the teardown.

> NOTE: The reference implementation does not have the check at the end of step 3.d, nor the one of step 2.b.i of [[ref:sec-applyspreadattachments]]. It calls the new attachment with the element that has been removed, and never calls the function that this call returns. This is a defect ([[ref:sec-annex-f-attach-after-cleanup-throw]]); the tests `14-element-directives/attach-change-cleanup-throws`, `attach-change-cleanup-throws-not-callable` and `attach-key-update-cleanup-throws` are expected failures.

- [[req:attach.call]] On mount, an attachment MUST be called once, as a function (with `undefined` as this value), with the host element as its only argument, in a `user` effect: when it is called, the host element is in the document, with its attributes, directives and content applied.
- [[req:attach.cleanup]] If the attachment returns a function, that function MUST be called, with no arguments, before the attachment is called again and when the host element is destroyed (after its removal from the document, [[ref:use.order.destroy]]). An exception thrown by that function is handled as an error thrown by a teardown function ([[ref:reactivity.error.teardown]]).
- [[req:attach.return.ignored]] A return value that is not callable MUST be ignored.
- [[req:attach.falsy]] If the attachment expression evaluates to a falsy value (`false`, `undefined`, `null`, `0`, `NaN`, `""`, ...), no attachment is applied and no error is thrown.
- [[req:attach.not-callable]] If the attachment expression evaluates to a truthy value that is not callable, a `TypeError` MUST be thrown from the effect that applies the attachment (and is handled as an error of that effect, [[ref:sec-handleerror]]).
- [[req:attach.change]] When a signal read by the attachment expression changes and the expression evaluates to a value that is not the same value (IsStrictlyEqual) as the previous one, the cleanup of the previous attachment (if any) MUST run, and then the new value, if it is truthy, MUST be called with the host element, in a new effect. If that cleanup throws and an error boundary that handles the exception destroys the host element, the new value MUST NOT be called.
- [[req:attach.same]] When the attachment expression is re-evaluated to the same function, the attachment MUST NOT be cleaned up nor called again.
- [[req:attach.to-falsy]] When the attachment expression changes to a falsy value, the cleanup of the previous attachment MUST run and no attachment is applied until the expression evaluates to a function again.
- [[req:attach.tracking]] Reads of signals made synchronously by the attachment function MUST be tracked: when one of them changes, the cleanup of the attachment MUST run and the attachment MUST be called again with the host element. Each attach tag of an element is re-run independently.
- [[req:attach.effect-context]] An attachment MUST be called while an effect is active, so that it may create effects with `$effect`; such effects are children of the attachment's effect, re-run independently of it, and are destroyed when the attachment is cleaned up.
- [[req:attach.multiple]] Each attach tag of an element MUST be applied independently, also when several attach tags of one element evaluate to the same function.
- [[req:attach.legacy]] Attach tags MUST behave as specified here in legacy mode as well as in runes mode.

**Hosts.**

- [[req:attach.special-elements]] An attach tag on `<svelte:window>`, `<svelte:document>` or `<svelte:body>` MUST call the attachment with the `Window` object, the `Document` object, or the `body` element of the document respectively.
- [[req:attach.svelte-element]] An attach tag on `<svelte:element>` MUST be applied to the element it renders; when a new element is created because the tag changes, the attachment of the old element is cleaned up and the attachment is applied to the new element.

## Attachment keys {#sec-attachment-keys}

An **attachment key** is a Symbol that the runtime recognizes as designating an attachment when it is the key of a property of an object spread onto an element. The function `createAttachmentKey` of the module `svelte/attachments` returns a new attachment key on each call ([[ref:sec-svelte-attachments]]). Whether other Symbols are recognized as attachment keys is implementation-defined (Annex E).

### Attachments in spread attributes {#sec-attach-spread}

When an element has spread attributes, the merged object of ApplySpreadAttributes ([[ref:sec-applyspreadattributes]]) also receives the own Symbol-keyed properties of the spread objects (as by object spread). Every time the merged object is recomputed, the runtime performs ApplySpreadAttachments(el, next, previous, effects) ([[ref:sec-applyspreadattachments]]), where effects is a mapping from Symbols to effects, initially empty and kept for the lifetime of the element, next is the merged object, and previous is the previous merged object (or undefined the first time).

#### ApplySpreadAttachments ( el, next, previous, effects ) {#sec-applyspreadattachments}

```algorithm
ApplySpreadAttachments(el, next, previous, effects)
1. For each Symbol s that has an entry in effects, in the order in which the entries were first added to effects, if ToBoolean(next[s]) is false (including when next has no property s), perform DestroyEffect(effects[s]).
2. For each own Symbol-keyed property s of next, in property order, do
   a. Let n be next[s].
   b. If s is an attachment key and (previous is undefined or IsStrictlyEqual(n, previous[s]) is false), then
      i. If effects has an entry for s, perform ? DestroyEffect(effects[s]). Then, if the effect that applies the attributes of el has been destroyed (an error boundary that handled an exception of the cleanup destroyed the element), return unused.
      ii. Set effects[s] to CreateEffect(branch, a closure with no parameters that performs ApplyAttachment(el, a closure with no parameters that returns n)).
3. Return unused.
```

- [[req:attach.key]] A property of a spread object whose key is an attachment key MUST be applied as an attachment of the element ([[ref:sec-applyattachment]]): the value is called with the element, and a returned function is its cleanup. It is not set as an attribute.
- [[req:attach.key.update]] When the merged object is recomputed and the value under an attachment key is the same value as before, the attachment MUST NOT be re-run; when it is a different value, the previous attachment MUST be cleaned up and the new value applied (unless an exception of that cleanup destroys the element, as in [[ref:attach.change]]); when it is falsy or the property is missing, the previous attachment MUST be cleaned up.

> NOTE: In the reference, an attachment that has been cleaned up because its property disappeared from the merged object is not applied again when the property comes back with the same value. This is a defect ([[ref:sec-annex-f-attach-key-returns]]): the value of the property has changed from undefined to the attachment.

- [[req:attach.key.server]] Server rendering MUST ignore Symbol-keyed properties of spread objects: they produce no attribute, and attachments are not called.

### Attachments on components {#sec-attach-component}

- [[req:attach.component.prop]] An attach tag on a component MUST add to the props of the component instance a property whose key is a new attachment key (one distinct key for each attach tag of the component tag, created once per instance). The key is a Symbol, so it is not listed by `Object.keys` of the props object.
- [[req:attach.component.spread]] When the component spreads its props object, or a rest props object containing that property ([[ref:sec-props-rest]]), or in legacy mode `$$props` or `$$restProps` ([[ref:sec-legacy-dollar-props]]), onto an element (also when the component is dynamic, as with `<svelte:component>` or a component tag whose name is a reactive binding, in which case each new instance receives the attachment), the attachment MUST be applied to that element as if the attach tag had been written on it: the value of the attachment expression is called with the element, and a returned function is called when the element is destroyed.
- [[req:attach.component.update]] When a signal read by the attachment expression changes and the expression evaluates to a different value, the cleanup of the previous attachment MUST run and the new value MUST be applied to the same element; when it evaluates to a falsy value, the previous attachment is cleaned up and nothing is applied.
- [[req:attach.component.stable]] When the props of a component change, but no signal read by the attachment expression of an attach tag on the component changes, the attachment applied through the spread MUST NOT be cleaned up nor called again.
- [[req:attach.component.unused]] If the component does not spread the property onto an element, the attachment MUST NOT be called.

The value stored under the attachment key, when the attachment expression is evaluated, and whether the attachment is cleaned up and called again when the expression is re-evaluated to the same function, are implementation-defined (Annex E).

> NOTE: The reference stores the value of the expression itself when the expression does not depend on state, and otherwise a wrapper function that evaluates the expression each time it is called and calls the result (or does nothing if the result is falsy); the wrapper is re-run, and so the attachment is cleaned up and called again, whenever a signal read by the expression changes, even if the result is the same function.

## Runtime semantics: server {#sec-attach-tag-server}

- [[req:attach.server]] Server rendering MUST NOT call attachments and MUST NOT evaluate attachment expressions, on elements and on components. An attach tag contributes nothing to the output, and an attach tag on a component adds no property to the props passed to it on the server.

## Runtime semantics: hydration {#sec-attach-tag-hydration}

- [[req:attach.hydrate]] When a component is hydrated, attachments MUST be applied as on the client, to the existing elements of the server-rendered HTML.
