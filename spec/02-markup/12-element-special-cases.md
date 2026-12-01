---
id: sec-element-special-cases
title: Elements with special content semantics
---

## The textarea element {#sec-textarea-value}

The value of a `textarea` element is given either by its content ([[ref:sec-raw-text-elements]]) or by a `value` attribute, never both ([[ref:markup.textarea.value-conflict]]). Two-way binding is defined in [[ref:sec-bind-targets]].

- [[req:html.textarea.static-content]] A `textarea` whose content is a single text node MUST be created with that text as its content (and therefore as its default value and value).
- [[req:html.textarea.dynamic-content]] A `textarea` whose content contains an expression tag MUST behave as if its content were a `value` attribute with the same chunks: the `value` property is set to the concatenation and updated when it changes. A leading line feed of the first text chunk is removed ([[ref:markup.whitespace.pre-newline]]).
- [[req:html.textarea.value-attribute]] A `value` attribute of a `textarea` MUST set its `value` property.
- [[req:html.textarea.server]] Server rendering MUST output the value of a `textarea` (from its `value` attribute or its content) as the escaped text content of the element, adding a line feed before a value that starts with a line feed so that the HTML parser keeps it.

## The select and option elements {#sec-select-option-value}

- [[req:html.option.value]] A `value` attribute of an `option` element MUST set the option's `value` property (to the empty String when the value is `undefined` or `null`), and the implementation MUST remember the original (unconverted) value as the option's value for `select` value matching and bindings ([[ref:sec-bind-targets]]).
- [[req:html.option.implicit-value]] An `option` element without a `value` attribute whose content is a single expression tag MUST use the value of that expression (not converted to a String) as its value for matching and bindings, while its text is rendered as usual.
- [[req:html.select.value]] A `value` attribute of a `select` element MUST select the first option whose value is the same as it (SameValue, comparing the underlying objects of state proxies), after the options have been created; if no option matches and the value is not `undefined`, no option is selected. The attribute is not set as a DOM attribute.
- [[req:html.select.value-update]] When the `value` attribute of a `select` changes, or when the options change, the selection MUST be updated to match.
- [[req:html.select.multiple-invalid]] For a `select` element with the `multiple` attribute, a `value` that is neither `undefined`, `null` nor an array MUST leave the selection unchanged, and in dev mode the runtime MUST emit the warning `select_multiple_invalid_value`.
- [[req:html.select.server]] Server rendering of a `select` with a `value` attribute MUST omit that attribute and add `selected=""` to each `option` whose value matches it (for `multiple`, each option whose value is included in the array).

## Customizable select {#sec-customizable-select}

A `select`, `optgroup` or `option` element has **rich content** if its content contains (at any depth, through blocks) a node other than a text node or a regular element, or a regular element that is not allowed by the classic content model: for `select`, an element other than `option` and `optgroup`, or a text node; for `optgroup`, an element other than `option`, or a text node; for `option`, any element.

- [[req:html.customizable-select.rich]] When the host supports elements inside `option` (as determined by parsing `<option><span>t</span></option>` inside a `select`), rich content MUST be rendered as DOM elements inside the `select`, `optgroup` or `option`. When the host does not support it, only the text content MUST be rendered.
- [[req:html.customizable-select.selectedcontent]] A `selectedcontent` element inside a `select` MUST be kept as a clone of the content of the selected option when the host supports customizable select elements.

## The template element {#sec-template-element}

- [[req:html.template.content]] The content of a `template` element MUST be instantiated into the element's template contents (its `content` document fragment), not as child nodes of the element.
- [[req:html.template.no-placement-check]] The children of a `template` element are exempt from the parent check of [[ref:sec-content-restrictions]].

## The pre element {#sec-pre-element}

The `pre` element preserves white space ([[ref:markup.whitespace.pre]]) and ignores a leading line feed ([[ref:markup.whitespace.pre-newline]]).
