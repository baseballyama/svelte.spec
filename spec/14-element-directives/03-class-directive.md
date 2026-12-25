---
id: sec-class-directive
title: The class directive
---

A `class:` directive adds a class name to its element when its value is truthy and removes it when its value is falsy.

## Syntax {#sec-class-directive-syntax}

```grammar
ClassDirective ::= "class:" ClassDirectiveNamePart ("|" ClassDirectiveNamePart)* ClassDirectiveValue
ClassDirectiveNamePart ::= [^\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}/>"'=|]*
ClassDirectiveValue ::= _ "=" _ AttributeValue / !(_ ["'])
```

The abstract syntax of a `class:` directive ([[ref:sec-element-directives-terminology]]) is:

- its **class name**: the first `ClassDirectiveNamePart` match, taken verbatim (it is case-sensitive and may contain `:`, `.`, `-`, `[`, `]`, `%` and any other code point allowed in an attribute name);
- its **modifiers**: the List of the following `ClassDirectiveNamePart` matches;
- its **value**: absent if `ClassDirectiveValue` matched the empty string, and otherwise the `AttributeValue` match, interpreted as an attribute value ([[ref:sec-attribute-values]]).

The **condition expression** of a `class:` directive is the expression of its value, which is a single expression value (see the early errors below). A directive without a value is a **shorthand** directive: its condition expression is an identifier reference whose name is the class name.

- [[req:class.syntax]] An implementation MUST accept every `class:` directive matched by `ClassDirective` on a regular element or a `<svelte:element>`, subject to the early errors below. White space is allowed around `=`, and a value consisting of a single expression chunk may be quoted (`class:a="{x}"` is equivalent to `class:a={x}`).
- [[req:class.shorthand]] A shorthand directive `class:name` MUST be equivalent to `class:name={name}`. This includes a name that refers to a store subscription ([[ref:sec-store-subscriptions]]): `class:$active` toggles the class `$active` according to the value of the store `active`.
- [[req:class.name.verbatim]] The class name MUST be used verbatim as the class: its case is preserved, and code points such as `:` and `-` are part of it (`class:sm:flex={x}` toggles the class `sm:flex`), and character references in it are not decoded (`class:a&amp;b={x}` toggles the class `a&amp;b`).
- [[req:class.modifiers]] Modifiers of a `class:` directive MUST be accepted and ignored.
- [[req:class.sequence]] The condition expression MAY be an unparenthesized sequence expression; its value is the value of the sequence expression.

> NOTE: Divergence from the reference (bug). On an element with spread attributes, the reference server renderer emits the bare identifier `$active` for `class:$active` (and for `class:$active={$active}`), without creating the store subscription, and throws a `ReferenceError`. The identity check was introduced by commit c70533a5a (sveltejs/svelte#11660), which only meant to make the generated code more efficient, and is not applied without spread attributes; the client and the server without spread attributes follow [[ref:class.shorthand]]. That the class is named `$active` was confirmed as expected in sveltejs/svelte#4104. The same defect makes a name that refers to a `$derived` binding use its getter instead of its value (sveltejs/svelte#19100, commit 1bd87db93, svelte 5.61.1, replaces the bare identifier with a read of the binding in these code paths). The test `14-element-directives/class-shorthand-derived-spread-server` covers it.

If a shorthand directive's class name is not an IdentifierName, or is a reserved word, the meaning of the directive is implementation-defined (Annex E).

## Static semantics: early errors {#sec-class-directive-early-errors}

- [[req:class.name.missing]] It is a compile error with code `directive_missing_name` if the class name of a `class:` directive is empty (as in `class:` or `class:|x`).
- [[req:class.value.invalid]] It is a compile error with code `directive_invalid_value` if a `class:` directive has a value that is not a single expression value: a value containing a text chunk (including `""`) or a value with more than one chunk.
- [[req:class.component]] It is a compile error with code `component_invalid_directive` if a `class:` directive is placed on a component ([[ref:sec-component-elements]]), including `<svelte:component>` and `<svelte:self>`.

Two `class:` directives of one element with the same class name are rejected with `attribute_duplicate` ([[ref:attr.duplicate]]); a `class:` directive and a `class` attribute do not conflict.

## Static semantics: unused selectors {#sec-class-directive-css}

- [[req:class.css]] For the detection of unused CSS selectors ([[ref:sec-styling]]), an element with a `class:` directive whose class name is *n* MUST be considered as possibly having the class *n*, so that a scoped selector `.n` that matches the element otherwise is not reported with `css_unused_selector`. A `class:` directive does not make the element match a class selector with another name.

## Runtime semantics: client {#sec-class-directive-runtime}

The `class:` directives of an element are combined with its `class` attribute ([[ref:sec-class-attribute]]), or with the `class` property of the merged object when the element has spread attributes ([[ref:sec-spread-attributes]]), and with the scoping class of the element, if any ([[ref:sec-styling]]).

### ClassTokenSet ( base, directives ) {#sec-classtokenset}

base is the class String of the `class` attribute ([[ref:sec-class-attribute]]), or null if the element has no `class` attribute or its class String is null. The class String is ToClassAttribute ([[ref:sec-toclassattribute]]) of the value of the attribute, which is converted with ToClassValue except in the cases given there: a quoted value (`class="{x}"`), a literal, a template literal and a binary expression. On an element with spread attributes and on `<svelte:element>`, base is ToClassAttribute(ToClassValue(*c*)), where *c* is the `class` property of the merged object ([[ref:sec-applyspreadattributes]]), also when the attribute is quoted. Thus `<p class="{['a', 'b']}" class:x={true}>` has the classes `a,b` and `x`, and with a spread attribute the classes `a`, `b` and `x`; directives is the List of (class name, condition value) pairs of the element's `class:` directives in source order.

```algorithm
ClassTokenSet(base, directives)
1. If base is null, let tokens be a new empty ordered set; otherwise let tokens be the ordered set of the tokens of base split on ASCII white space.
2. If the element has a scoping class, append it to tokens.
3. For each (name, value) of directives, in order, do
   a. If ToBoolean(value) is true, append name to tokens.
   b. Else, remove name from tokens.
4. Return tokens.
```

- [[req:class.truthy]] The class name of a `class:` directive MUST be in the element's class list if and only if the value of the condition expression is truthy (ToBoolean).
- [[req:class.precedence]] A `class:` directive MUST take precedence over the `class` attribute, whatever their relative order in the start tag: a class name that occurs in the value of the `class` attribute (after the conversion of [[ref:sec-classtokenset]], so also as a key of an object or an element of an array that is converted with ToClassValue) is removed when the directive's value is falsy, and a truthy directive adds its class name whether or not the `class` attribute contains it. The other classes of the `class` attribute are unaffected.
- [[req:class.set]] The set of classes of the element MUST be the set of tokens of ClassTokenSet(base, directives).
- [[req:class.update]] When the value of a condition expression changes, the class MUST be added or removed accordingly; when the value of the `class` attribute changes, the class list MUST be recomputed with ClassTokenSet from the new value and the current directive values. Whether an Object that is the value of a `class` attribute and is not converted with ToClassValue (`class="{list}"`) counts as changed when it is mutated in place is implementation-defined (Annex E).
- [[req:class.no-attribute]] After mounting, an element with `class:` directives MUST NOT have a `class` attribute if the set of tokens of ClassTokenSet(base, directives) is empty, whether or not the element has a `class` attribute (as in `<div class="a" class:a={false}>` or `<p class={null} class:a={false}>`). When base contains a white space code point, it is implementation-defined whether the element instead has a `class` attribute whose value consists of white space only (Annex E).
- [[req:class.spread]] On an element with spread attributes, the base MUST be the class of the merged object (converted with ToClassValue), and the directives MUST be applied on top of it as above, on mount and whenever the merged object is recomputed.
- [[req:class.svg]] `class:` directives on SVG and MathML elements MUST behave as on HTML elements (the class is set through the `class` attribute).
- [[req:class.svelte-element]] `class:` directives on `<svelte:element>` MUST apply to the element it renders.

How many times, and when, a condition expression is evaluated is implementation-defined, except as required by [[ref:class.update]] (Annex E); the reference evaluates each condition expression only when a signal it read changes.

> NOTE: On an element with spread attributes and on `<svelte:element>`, the reference client drops a `class` value `0`, `false` or another falsy primitive value from the class list when the element has a `class:` directive or a scoping class, so `<p {...{ class: 0 }} class:x={true}>` has the class `x` only; server rendering outputs `0 x`. This is a defect (Annex F; tests `14-element-directives/class-spread-falsy-primitive`, `class-spread-falsy-scoped` and `class-svelte-element-falsy-primitive`). On `<svelte:element>`, reference server rendering does not convert a quoted `class` value with ToClassValue, as the client does; this is a defect too (Annex F; test `14-element-directives/class-quoted-svelte-element`). A `class:__proto__` directive has no effect in the reference (Annex F; test `14-element-directives/class-name-proto`).

The order of the classes in the value of the `class` attribute, the white space between them, whether a class that is both in the `class` attribute and set by a truthy directive appears once or twice in the attribute value, and whether an empty `class` attribute remains when the set becomes empty after an update, are implementation-defined (Annex E).

> NOTE: `class:` directives on `<svelte:window>`, `<svelte:document>` and `<svelte:body>` are accepted by the reference and have no effect; this is implementation-defined (Annex E).

## Runtime semantics: server {#sec-class-directive-server}

- [[req:class.server]] Server rendering MUST serialize the `class` attribute of an element with `class:` directives so that its set of classes is the set of tokens of ClassTokenSet(base, directives), and MUST omit the attribute when that set is empty, except that when base contains a white space code point it is implementation-defined whether an attribute whose value consists of white space only is emitted instead (Annex E). The value is escaped as an attribute value ([[ref:attr.server.escape]]), so a class name containing `&` or `<` is preserved.

## Runtime semantics: hydration {#sec-class-directive-hydration}

- [[req:class.hydrate]] After hydration, the set of classes of the element MUST be as on the client, and later changes MUST update it as on the client.
