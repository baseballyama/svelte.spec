---
id: sec-bind-targets
title: Binding names and targets
---

A `bind:` directive may appear on a regular element, on `svelte:element`, on `svelte:window`, `svelte:document` and `svelte:body`, and on a component (a component element, `svelte:component` or `svelte:self`). For a component, any binding name is accepted and binds a prop ([[ref:sec-bind-component-props]]). For the other bound elements, the binding name must be one of the names of the table below.

## Binding table {#sec-bind-targets-table}

The **element name** of a bound element is its tag name for a regular element, and `svelte:element`, `svelte:window`, `svelte:document` or `svelte:body` for the special elements. In the column "valid on", "any" means every bound element other than a component except those listed after "not"; the restriction applies to the element name, so a binding restricted to `input` is rejected on `svelte:element` whatever its tag. "Two-way" bindings write the bound value to the element; "read-only" bindings only read the element. The column "events" lists the events after which the bound value is read again (in addition to the times given by the clause of the binding). The last column says whether server rendering outputs anything for the binding ([[ref:sec-bind-server]]).

| Binding name | Valid on | Direction | Events | Clause | Server |
|---|---|---|---|---|---|
| `value` | `input`, `textarea`, `select` | two-way | `input` (`change` for `select`) | [[ref:sec-bind-value]], [[ref:sec-bind-select]] | yes |
| `checked` | `input` (static `type="checkbox"`) | two-way | `change` | [[ref:sec-bind-checked]] | yes |
| `indeterminate` | `input` | two-way | `change` | [[ref:sec-bind-checked]] | no |
| `group` | `input` | two-way | `change` | [[ref:sec-bind-group]] | yes |
| `files` | `input` (static `type="file"`) | two-way | `change` | [[ref:sec-bind-files]] | no |
| `innerHTML`, `innerText`, `textContent` | any, not `svelte:window`, `svelte:document` | two-way | `input` | [[ref:sec-bind-contenteditable]] | yes |
| `open` | `details` | two-way | `toggle` | [[ref:sec-bind-other]] | yes |
| `focused` | any | read-only | `focus`, `blur` | [[ref:sec-bind-other]] | no |
| `clientWidth`, `clientHeight`, `offsetWidth`, `offsetHeight` | any, not `svelte:window`, `svelte:document` | read-only | resize | [[ref:sec-bind-dimensions]] | no |
| `contentRect`, `contentBoxSize`, `borderBoxSize`, `devicePixelContentBoxSize` | any, not `svelte:window`, `svelte:document` | read-only | resize | [[ref:sec-bind-dimensions]] | no |
| `currentTime`, `paused`, `volume`, `muted`, `playbackRate` | `audio`, `video` | two-way | see [[ref:sec-bind-media]] | [[ref:sec-bind-media]] | no |
| `duration`, `buffered`, `seekable`, `played`, `seeking`, `ended`, `readyState` | `audio`, `video` | read-only | see [[ref:sec-bind-media]] | [[ref:sec-bind-media]] | no |
| `videoWidth`, `videoHeight` | `video` | read-only | `resize` | [[ref:sec-bind-media]] | no |
| `naturalWidth`, `naturalHeight` | `img` | read-only | `load` | [[ref:sec-bind-media]] | no |
| `innerWidth`, `innerHeight`, `outerWidth`, `outerHeight`, `scrollX`, `scrollY`, `online`, `devicePixelRatio` | `svelte:window` | see [[ref:sec-svelte-window]] | | [[ref:sec-svelte-window]] | no |
| `activeElement`, `fullscreenElement`, `pointerLockElement`, `visibilityState` | `svelte:document` | read-only | | [[ref:sec-svelte-document]] | no |
| `this` | any | see [[ref:sec-bind-this]] | | [[ref:sec-bind-this]] | no |

## Static semantics: early errors {#sec-bind-targets-early-errors}

The following rules apply to a `bind:` directive whose bound element is a regular element, `svelte:element`, `svelte:window`, `svelte:document` or `svelte:body`; let *name* be its binding name and *element* its element name. They are checked in the order given by ValidateBindTarget below.

- [[req:bind.target.unknown-name]] It is a compile error with code `bind_invalid_name` if *name* is not a binding name of the table. Binding names are case-sensitive (`bind:clientwidth` is rejected), and a name that contains a further colon (`bind:value:x`) is not in the table.
- [[req:bind.target.valid-elements]] It is a compile error with code `bind_invalid_target` if the table restricts *name* to a list of elements that does not contain *element*.
- [[req:bind.target.invalid-elements]] It is a compile error with code `bind_invalid_name` if *name* is a binding marked "any, not `svelte:window`, `svelte:document`" and *element* is `svelte:window` or `svelte:document`.
- [[req:bind.target.general]] A binding marked "any" in the table MUST be accepted on every other bound element, including `svelte:element`, `svelte:body`, custom elements, SVG and MathML elements (subject to the rules below and to the early errors of the element); `focused` and `this` are also accepted on `svelte:window` and `svelte:document`.
- [[req:bind.target.input-type]] If *element* is `input` and *name* is not `this`, and the start tag has a `type` attribute: it is a compile error with code `attribute_invalid_type` if that attribute has no value (`<input type>`), or if its value is not static text and *name* is not `value`. A dynamic `type` is allowed with `bind:value` and with `bind:this`.
- [[req:bind.target.checked-type]] If *element* is `input`, *name* is `checked`, and the start tag has no `type` attribute or a static `type` attribute whose value is not `checkbox`, it is a compile error with code `bind_invalid_target`. (Radio buttons use `bind:group`.)
- [[req:bind.target.files-type]] If *element* is `input`, *name* is `files`, and the start tag has no `type` attribute or a static `type` attribute whose value is not `file`, it is a compile error with code `bind_invalid_target`. The comparisons of this rule and of [[ref:bind.target.checked-type]] are case-sensitive.
- [[req:bind.target.select-multiple]] If *element* is `select`, *name* is not `this`, and the start tag has a `multiple` attribute whose value is not static text and is not absent (`multiple={x}`, `{multiple}`, `multiple="{x}"`), it is a compile error with code `attribute_invalid_multiple`. A valueless or static `multiple` attribute is allowed; the multiple-ness of a bound `select` is fixed.
- [[req:bind.target.svg-offset-width]] It is a compile error with code `bind_invalid_target` if *name* is `offsetWidth` and *element* is an SVG element name ([[ref:sec-namespaces]]; the comparison is case-sensitive). The rule depends on the tag name only, not on the namespace of the element: `font` and `unknown` are rejected outside `svg`, while elements whose tag names are not SVG element names, such as `a` and `title` inside `svg`, are accepted. The other dimension bindings, including `offsetHeight`, are accepted on SVG elements.
- [[req:bind.target.contenteditable]] If *name* is `innerHTML`, `innerText` or `textContent` (which are therefore never accepted on `svelte:body`: without a `contenteditable` attribute this rule rejects them, and the attribute is rejected by [[ref:svelte-body.attributes]]): it is a compile error with code `attribute_contenteditable_missing` if the start tag has no `contenteditable` attribute (a `contenteditable` property of a spread attribute does not count), and with code `attribute_contenteditable_dynamic` if the `contenteditable` attribute has a value that is not static text. A valueless or static `contenteditable` attribute is accepted, whatever its value.

A static text value is an attribute value without expression tags; a valueless attribute (`type`, `multiple`, `contenteditable` alone) has the value true.

- [[req:bind.target.attribute-names]] The `type`, `multiple` and `contenteditable` attributes of the rules above are the attributes ([[ref:sec-attributes]]) of the start tag whose names are exactly `type`, `multiple` and `contenteditable` (case-sensitive comparison); attributes such as `TYPE`, `MULTIPLE` or `CONTENTEDITABLE`, and properties of spread attributes, are not considered. For example `<input TYPE="checkbox" bind:checked>` is rejected with `bind_invalid_target` as if it had no `type` attribute.

- [[req:bind.target.component]] On a component, any binding name MUST be accepted, including names of the table such as `value` and `group`, and names that are not in it; the rules above do not apply.

### ValidateBindTarget ( directive, element ) {#sec-validatebindtarget}

```algorithm
ValidateBindTarget(directive, element)
1. Let name be the binding name of directive.
2. If name is not a binding name of the table, throw a compile error with code `bind_invalid_name`.
3. If the table restricts name to a list of elements that does not contain the element name of element, throw a compile error with code `bind_invalid_target`.
4. If the table marks name as not valid on the element name of element, throw a compile error with code `bind_invalid_name`.
5. If the element name is `input` and name is not `this`, then
   a. Let type be the `type` attribute of element, if any.
   b. If type exists and its value is not static text, then
      i. If name is not `value` or type has no value, throw a compile error with code `attribute_invalid_type`.
   c. Else,
      i. If name is `checked` and type does not exist or its value is not `checkbox`, throw a compile error with code `bind_invalid_target`.
      ii. If name is `files` and type does not exist or its value is not `file`, throw a compile error with code `bind_invalid_target`.
6. If the element name is `select` and name is not `this`, and element has a `multiple` attribute whose value is neither static text nor true, throw a compile error with code `attribute_invalid_multiple`.
7. If name is `offsetWidth` and the element name is an SVG element name, throw a compile error with code `bind_invalid_target`.
8. If name is `innerHTML`, `innerText` or `textContent`, then
   a. If element has no `contenteditable` attribute, throw a compile error with code `attribute_contenteditable_missing`.
   b. If its value is neither static text nor true, throw a compile error with code `attribute_contenteditable_dynamic`.
9. Return unused.
```

The checks of ValidateBindTarget are made after the early errors of [[ref:sec-bind-directive-early-errors]] that concern the directive text and value, and before those that concern the binding expression. Which code is reported when a directive violates several rules of this chapter is otherwise implementation-defined.

> NOTE: The messages of `bind_invalid_name` may suggest a similar valid name; messages are not normative.
