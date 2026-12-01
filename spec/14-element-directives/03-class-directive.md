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
- [[req:class.shorthand]] A shorthand directive `class:name` MUST be equivalent to `class:name={name}`.
- [[req:class.name.verbatim]] The class name MUST be used verbatim as the class: its case is preserved, and code points such as `:` and `-` are part of it (`class:sm:flex={x}` toggles the class `sm:flex`).
- [[req:class.modifiers]] Modifiers of a `class:` directive MUST be accepted and ignored.
- [[req:class.sequence]] The condition expression MAY be an unparenthesized sequence expression; its value is the value of the sequence expression.

If a shorthand directive's class name is not an IdentifierName, or is a reserved word, the meaning of the directive is implementation-defined (Annex E).

## Static semantics: early errors {#sec-class-directive-early-errors}

- [[req:class.name.missing]] It is a compile error with code `directive_missing_name` if the class name of a `class:` directive is empty (as in `class:` or `class:|x`).
- [[req:class.value.invalid]] It is a compile error with code `directive_invalid_value` if a `class:` directive has a value that is not a single expression value: a value containing a text chunk (including `""`) or a value with more than one chunk.
- [[req:class.component]] It is a compile error with code `component_invalid_directive` if a `class:` directive is placed on a component ([[ref:sec-component-elements]]).

Two `class:` directives of one element with the same class name are rejected with `attribute_duplicate` ([[ref:attr.duplicate]]); a `class:` directive and a `class` attribute do not conflict.

## Static semantics: unused selectors {#sec-class-directive-css}

- [[req:class.css]] For the detection of unused CSS selectors ([[ref:sec-styling]]), an element with a `class:` directive whose class name is *n* MUST be considered as possibly having the class *n*, so that a scoped selector `.n` that matches the element otherwise is not reported with `css_unused_selector`. A `class:` directive does not make the element match a class selector with another name.

## Runtime semantics: client {#sec-class-directive-runtime}

The `class:` directives of an element are combined with its `class` attribute ([[ref:sec-class-attribute]]), or with the `class` property of the merged object when the element has spread attributes ([[ref:sec-spread-attributes]]), and with the scoping class of the element, if any ([[ref:sec-styling]]).

### ClassTokenSet ( base, directives ) {#sec-classtokenset}

base is the computed class String of the `class` attribute (ToClassAttribute(ToClassValue(value)), [[ref:sec-toclassattribute]]), or null if the element has no `class` attribute; directives is the List of (class name, condition value) pairs of the element's `class:` directives in source order.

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
- [[req:class.precedence]] A `class:` directive MUST take precedence over the `class` attribute: a class name that occurs in the value of the `class` attribute (after conversion with ToClassValue, so also as a key of an object or an element of an array) is removed when the directive's value is falsy, and a truthy directive adds its class name whether or not the `class` attribute contains it. The other classes of the `class` attribute are unaffected.
- [[req:class.set]] The set of classes of the element MUST be the set of tokens of ClassTokenSet(base, directives).
- [[req:class.update]] When the value of a condition expression changes, the class MUST be added or removed accordingly; when the value of the `class` attribute changes, the class list MUST be recomputed with ClassTokenSet from the new value and the current directive values.
- [[req:class.no-attribute]] An element with `class:` directives and without a `class` attribute MUST NOT have a `class` attribute after mounting if no condition is truthy and it has no scoping class.
- [[req:class.spread]] On an element with spread attributes, the base MUST be the class of the merged object (converted with ToClassValue), and the directives MUST be applied on top of it as above, on mount and whenever the merged object is recomputed.
- [[req:class.svg]] `class:` directives on SVG and MathML elements MUST behave as on HTML elements (the class is set through the `class` attribute).
- [[req:class.svelte-element]] `class:` directives on `<svelte:element>` MUST apply to the element it renders.

The order of the classes in the value of the `class` attribute, the white space between them, whether a class that is both in the `class` attribute and set by a truthy directive appears once or twice in the attribute value, and whether an empty `class` attribute remains when the set becomes empty after an update, are implementation-defined (Annex E).

> NOTE: `class:` directives on `<svelte:window>`, `<svelte:document>` and `<svelte:body>` are accepted by the reference and have no effect; this is implementation-defined (Annex E).

## Runtime semantics: server {#sec-class-directive-server}

- [[req:class.server]] Server rendering MUST serialize the `class` attribute of an element with `class:` directives so that its set of classes is the set of tokens of ClassTokenSet(base, directives), and MUST omit the attribute when that set is empty.

## Runtime semantics: hydration {#sec-class-directive-hydration}

- [[req:class.hydrate]] After hydration, the set of classes of the element MUST be as on the client, and later changes MUST update it as on the client.
