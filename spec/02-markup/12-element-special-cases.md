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

> NOTE: The reference adds the line feed only when the first chunk of the value is a text chunk that starts with a line feed, although the comment at that place says that the additional line feed is required to restore the leading one (HTML standard, restrictions on the content of `textarea`). For a value whose first chunk is an expression (for example `value={'\n' + x}`), it outputs the value unchanged, so that the HTML parser drops its leading line feed and the server-rendered `textarea` has a different value than the client-rendered one until hydration sets the `value` property. This is a defect of the reference; sveltejs/svelte#19073 (open) adds the line feed at run time for the textareas it changes (spread attributes and `svelte:element`), and sveltejs/svelte#7280 is the origin of the rule for text chunks.
- [[req:html.textarea.server-default-value]] Server rendering of a `textarea` with a `defaultValue` attribute and no `value` attribute or content MUST output the `defaultValue` as the escaped text content of the element, as the client does by setting the `defaultValue` property.

> NOTE: The reference server renderer omits the `defaultValue` attribute of a `textarea` and renders an empty element. This is a defect of the reference, reported as sveltejs/svelte#18446 (open; a maintainer retitled it to the `textarea` case after sveltejs/svelte#18733, commit b580455c9, corrected `input`). sveltejs/svelte#18771 and sveltejs/svelte#18911 (both open) correct it; sveltejs/svelte#19072 (open) reports the spread case.

## The select and option elements {#sec-select-option-value}

- [[req:html.option.value]] A `value` attribute of an `option` element MUST set the option's `value` property (to the empty String when the value is `undefined` or `null`), and the implementation MUST remember the original (unconverted) value as the option's value for `select` value matching and bindings ([[ref:sec-bind-targets]]).
- [[req:html.option.implicit-value]] An `option` element without a `value` attribute whose content is a single expression tag MUST use the value of that expression (not converted to a String) as its value for matching and bindings, while its text is rendered as usual.
- [[req:html.select.value]] A `value` attribute of a `select` element MUST select the first option whose value is the same as it (SameValue, comparing the underlying objects of state proxies), after the options have been created; if no option matches and the value is not `undefined`, no option is selected. The attribute is not set as a DOM attribute.
- [[req:html.select.value-update]] When the `value` attribute of a `select` changes, or when the options change, the selection MUST be updated to match.
- [[req:html.select.multiple-invalid]] For a `select` element with the `multiple` attribute, a `value` that is neither `undefined`, `null` nor an array MUST leave the selection unchanged, and in dev mode the runtime MUST emit the warning `select_multiple_invalid_value`.
- [[req:html.select.default-value]] A `defaultValue` attribute of a `select` element without `bind:value` MUST be applied after the options of the `select` have been created: each option whose value is the same as it (SameValue; for `multiple`, included in it, when it is an array) gets the `selected` content attribute, and the others lose it, so that the selection and a form reset follow it. When the value changes, the `selected` attributes are updated, without changing the current selection of a `select` whose selection has been set otherwise. The attribute is not set as a DOM attribute. Server rendering MUST omit the attribute and render the matching options with `selected=""`, as for a `value` attribute ([[ref:html.select.server]]), when the `select` has no `value` attribute (or its value is `undefined`). The interaction with `bind:value` is defined in [[ref:bind.select.default-value]].
- [[req:html.select.server]] Server rendering of a `select` with a `value` attribute MUST omit that attribute and add `selected=""` to each `option` whose value matches it (for `multiple`, each option whose value is included in the array).
- [[req:html.select.server-compare]] For server rendering, the value of an `option` is the value of its `value` attribute (not converted to a String) if it has one, else the value of its expression tag when its content is a single expression tag ([[ref:html.option.implicit-value]]), else, when its content consists of text only, that text (decoded, after the white space handling of [[ref:sec-whitespace]], and not escaped). For a `select` without the `multiple` attribute, or whose value is not an array, an option matches when IsStrictlyEqual(option value, select value) is true. For a `select` with the `multiple` attribute whose value is an array, an option matches when the array contains an element e such that SameValueZero(e, option value) is true (as `Array.prototype.includes`).

> NOTE: This differs from the client, which compares with SameValue ([[ref:html.select.value]]): for `value={-0}` and an option with `value={0}`, server rendering selects the option and the client does not; for a single `select` with `value={NaN}` and an option with `value={NaN}`, the client selects the option and server rendering does not. Hydration applies the client rule. The value used for an option whose content is neither text only nor a single expression tag (for example text and an expression tag, elements, or blocks) is implementation-defined (Annex E).

## Customizable select {#sec-customizable-select}

A `select`, `optgroup` or `option` element has **rich content** if its content contains (at any depth, through blocks) a node other than a text node or a regular element, or a regular element that is not allowed by the classic content model: for `select`, an element other than `option` and `optgroup`, or a text node; for `optgroup`, an element other than `option`, or a text node; for `option`, any element.

- [[req:html.customizable-select.rich]] On the client, rich content MUST be rendered as DOM elements inside the `select`, `optgroup` or `option`, whether or not the host's HTML parser supports elements inside `option`. On a host whose HTML parser does not support it, the implementation creates the rich content with DOM operations instead of an HTML template, and during hydration it discards the content that the HTML parser created from the server output and creates the rich content anew.
- [[req:html.customizable-select.selectedcontent]] A `selectedcontent` element inside a `select` MUST be kept as a clone of the content of the selected option when the host supports customizable select elements. On a host that does not support them, the `selectedcontent` element MUST be rendered as an ordinary element and its content is left unchanged.

> NOTE: How support is detected is implementation-defined (Annex E); the reference parses `<option><span>t</span></option>` inside a `select` and checks whether the `span` element is kept. The conformance environment (jsdom) supports neither elements inside `option` nor customizable select elements, so only the behavior for unsupported hosts is tested.

## The template element {#sec-template-element}

- [[req:html.template.content]] The content of a `template` element MUST be instantiated into the element's template contents (its `content` document fragment), not as child nodes of the element.
- [[req:html.template.no-placement-check]] The children of a `template` element are exempt from the parent check of [[ref:sec-content-restrictions]].

## The pre element {#sec-pre-element}

The `pre` element preserves white space ([[ref:markup.whitespace.pre]]) and ignores a leading line feed ([[ref:markup.whitespace.pre-newline]]).
