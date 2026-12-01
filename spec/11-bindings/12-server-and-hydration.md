---
id: sec-bind-server
title: Server rendering and hydration of bindings
---

## Runtime semantics: server {#sec-bind-server-rendering}

Server rendering evaluates a binding at most once, when the bound element is rendered, and never assigns the bound value from an element. The **server value** of a binding is the value of its binding expression, or the result of calling its getter for a function binding.

- [[req:bind.server.omitted]] A binding whose row of [[ref:sec-bind-targets-table]] says "no" in the column "Server", and `bind:this`, MUST NOT contribute anything to the server output.
- [[req:bind.server.value]] `bind:value` on an `input` MUST be rendered as a `value` attribute with the server value, as an attribute `value={...}` with that value would be ([[ref:sec-attribute-runtime]]); in particular a nullish value renders no attribute.
- [[req:bind.server.file-value]] `bind:value` on an `input` whose static `type` attribute is `file` MUST NOT be rendered, whatever the order of the `type` attribute and the directive in the start tag.
- [[req:bind.server.default-value]] If the server value of `bind:value` on an `input` is `undefined` or `null` and the element has a `defaultValue` attribute, the `value` attribute MUST be rendered with the value of `defaultValue`, as the client shows it ([[ref:bind.value.default-value]]).
- [[req:bind.server.textarea]] `bind:value` on a `textarea` MUST render the children of the element if the server value is `undefined`, `null` or the empty String, and otherwise ToString of the server value, escaped, as the content of the element (so `0` and `false` render as `0` and `false`).
- [[req:bind.server.select]] `bind:value` on a `select` MUST NOT be rendered as an attribute; instead the options whose option value is the same as the server value (for `multiple`, included in it) are rendered with the `selected` attribute, as for a `value` attribute ([[ref:html.select.server]]). If the server value is `undefined`, the value of the `defaultValue` attribute of the `select`, if any, is used instead.
- [[req:bind.server.checked]] `bind:checked` MUST be rendered as the boolean attribute `checked`, present exactly when the server value is truthy.
- [[req:bind.server.group]] `bind:group` on an `input` that has a `value` attribute MUST be rendered as the boolean attribute `checked`: for a checkbox (static `type="checkbox"`), present exactly when the server value includes the value of the `value` attribute; otherwise present exactly when the server value is that value (strict equality). Without a `value` attribute nothing is rendered.
- [[req:bind.server.group-nullish]] For a checkbox group member whose server value is `undefined` or `null`, the `checked` attribute MUST NOT be rendered (as on the client, a nullish value counts as an empty array).
- [[req:bind.server.open]] `bind:open` MUST be rendered as the boolean attribute `open`, present exactly when the server value is truthy.
- [[req:bind.server.content]] `bind:textContent` and `bind:innerText` MUST render the children of the element if the server value is `undefined`, `null` or the empty String, and otherwise ToString of the server value, escaped, as the content of the element. `bind:innerHTML` MUST render the children of the element if the server value is falsy, and otherwise ToString of the server value, without escaping.
- [[req:bind.server.spread]] On an element that also has a spread attribute, a rendered binding MUST take precedence over a property of the same name of the spread object, whatever their order in the start tag, as on the client ([[ref:bind.runtime.spread]]).
- [[req:bind.server.function]] For a function binding, the server value is the value returned by the getter; the setter is not called.

The attribute name rendered for a binding is the binding name, lower-cased for elements in the HTML namespace. Bindings on components are rendered as specified by [[ref:sec-bindable-rune-server]].

> NOTE: For [[ref:bind.server.default-value]], the reference implementation renders no `value` attribute when the bound value is nullish and a `defaultValue` attribute is present, so the server output differs from what the client shows ([[ref:bind.value.default-value]]); for [[ref:bind.server.group-nullish]] the reference implementation throws a `TypeError` while rendering. Both are treated as defects; the corresponding tests are proposed expected failures.

> NOTE: The reference implementation deviates from this clause in three further cases, treated as defects with proposed expected failures: for [[ref:bind.server.file-value]] it only looks for a `type="file"` attribute before the directive, so `<input bind:value type="file">` renders a `value` attribute; for [[ref:bind.server.omitted]], on a `select` that has `bind:value` (or a `value` or `defaultValue` attribute, or a spread attribute), it renders every other binding of the element as an attribute, including `bind:this` and bindings marked "no" (`<select bind:value bind:clientWidth={w}>` renders `clientwidth="..."`); and for [[ref:bind.server.spread]] it renders whichever of the binding and the spread property comes later in the start tag.

## Runtime semantics: hydration {#sec-bind-hydration}

Bindings are set up during hydration as on the client ([[ref:sec-bind-runtime-setup]]), with the following differences.

- [[req:bind.hydrate.user-input]] If, when `bind:value` or `bind:checked` is set up during hydration, the value (checked) property of the input differs from its defaultValue (defaultChecked) property, which happens when the user changed the server-rendered input before hydration reached it, the binding MUST keep the property and assign it to the bound value instead of overwriting it ([[ref:sec-bindvalue]], [[ref:sec-bindchecked]]).
- [[req:bind.hydrate.group]] If, when `bind:group` is set up during hydration, the checked property of a member differs from its defaultChecked property, the binding effect MUST NOT change the member, and at the next microtask the binding MUST assign the value derived from the DOM: for a checkbox group, the array that a `change` event would assign; for a radio group, the group value of the first checked member in member order.
- [[req:bind.hydrate.textarea-children]] A bound `textarea` whose bound value is `undefined` or `null` MUST, after hydration, have the children rendered by the server as its value, and the binding MUST assign it, as after a client mount ([[ref:bind.value.textarea]]).
- [[req:bind.hydrate.files]] When `bind:files` is set up during hydration and the files property of the input is not null, the binding MUST assign it.
- [[req:bind.hydrate.remove-defaults]] For an `input` with `bind:value`, `bind:checked` or `bind:group` (and without `defaultValue` or `defaultChecked` attributes), the `value` and `checked` content attributes rendered by the server MUST be removed after hydration, keeping the current property values, so that a later form reset resets to the values the client would have used.

> NOTE: For [[ref:bind.hydrate.textarea-children]], the reference implementation removes the child text rendered by the server for every `textarea` with `bind:value` before setting up the binding, so with a nullish bound value the textarea is empty after hydration and the bound value stays nullish, while a client mount gives it the text of the children. This is treated as a defect; the corresponding test is a proposed expected failure. The removal happens no later than when a form reset handler of the element runs; its exact time is implementation-defined.
