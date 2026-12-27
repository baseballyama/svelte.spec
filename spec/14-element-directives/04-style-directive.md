---
id: sec-style-directive
title: The style directive
---

A `style:` directive sets one CSS property in the inline style of its element, or removes it.

## Syntax {#sec-style-directive-syntax}

```grammar
StyleDirective ::= "style:" StyleDirectiveNamePart ("|" StyleDirectiveNamePart)* StyleDirectiveValue
StyleDirectiveNamePart ::= [^\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}/>"'=|]*
StyleDirectiveValue ::= _ "=" _ AttributeValue / !(_ ["'])
```

The abstract syntax of a `style:` directive ([[ref:sec-element-directives-terminology]]) is:

- its **property name**: the first `StyleDirectiveNamePart` match;
- its **modifiers**: the List of the following `StyleDirectiveNamePart` matches;
- its **value**: absent if `StyleDirectiveValue` matched the empty string, and otherwise the `AttributeValue` match, interpreted as an attribute value ([[ref:sec-attribute-values]]).

Unlike other directives, the value of a `style:` directive may contain text: it is evaluated with EvaluateAttributeValue ([[ref:sec-evaluateattributevalue]]). A directive without a value is a **shorthand** directive, whose value is an identifier reference whose name is the property name.

The **CSS name** of a `style:` directive is its property name if the property name starts with `--` (a custom property), and the property name converted to ASCII lowercase otherwise. The directive is **important** if its modifiers are « `important` ».

- [[req:style.syntax]] An implementation MUST accept every `style:` directive matched by `StyleDirective` on a regular element or a `<svelte:element>`, subject to the early errors below. White space is allowed around `=`.
- [[req:style.text-value]] The value of a `style:` directive MAY be a text (`style:color="red"`, `style:color=red`), a sequence of text and expression chunks (`style:width="{w}px"`), or an empty quoted value; its value is EvaluateAttributeValue of it. No `directive_invalid_value` error applies.
- [[req:style.shorthand]] A shorthand directive `style:name` MUST be equivalent to `style:name={name}`. This includes a name that refers to a store subscription ([[ref:sec-store-subscriptions]]): `style:$color` is equivalent to `style:$color={$color}`. Its CSS name is `$color`, which is not the name of a CSS property, so the declaration it produces is dropped when the inline style is parsed; the store value is still converted with StyleDirectiveString.
- [[req:style.sequence]] The expression of a single expression value MAY be an unparenthesized sequence expression; its value is the value of the sequence expression.

> NOTE: Divergence from the reference (bug). The reference server renderer emits the bare identifier `$color` for `style:$color`, with and without spread attributes, without creating the store subscription, and throws a `ReferenceError`; `style:$color={$color}` and the client follow [[ref:style.shorthand]]. The bare identifier dates from commit fe8a9ce31 (the initial Svelte 5 server transform) and is kept by commits c70533a5a (sveltejs/svelte#11660), 75ea6da9c (sveltejs/svelte#12596) and 30562b878 (sveltejs/svelte#15418); in Svelte 4 the shorthand was an ordinary identifier expression. Other omissions of the `style:` shorthand, which has no expression node, were fixed as bugs in sveltejs/svelte#11421 and sveltejs/svelte#12392. The same defect makes a name that refers to a `$derived` binding use its getter instead of its value (sveltejs/svelte#19100, commit 1bd87db93, svelte 5.61.1, replaces the bare identifier with a read of the binding in these code paths). The test `14-element-directives/style-shorthand-derived-server` covers it.

If a shorthand directive's property name is not an IdentifierName, or is a reserved word, the meaning of the directive is implementation-defined (Annex E).

## Static semantics: early errors {#sec-style-directive-early-errors}

- [[req:style.name.missing]] It is a compile error with code `directive_missing_name` if the property name of a `style:` directive is empty (as in `style:` or `style:|important`).
- [[req:style.modifier.invalid]] It is a compile error with code `style_directive_invalid_modifier` if a `style:` directive has more than one modifier, or a modifier other than `important` (including an empty modifier, as in `style:color|`).
- [[req:style.component]] It is a compile error with code `component_invalid_directive` if a `style:` directive is placed on a component ([[ref:sec-component-elements]]), including `<svelte:component>` and `<svelte:self>`.

- [[req:style.duplicate]] It is a compile error with code `attribute_duplicate` ([[ref:attr.duplicate]]) if two `style:` directives of one element have the same property name, whatever their modifiers and values (including a shorthand directive and a directive with a value), except the name `this` ([[ref:attr.duplicate]]). Property names are compared case-sensitively: `style:color` and `style:COLOR` do not conflict. A `style:` directive and a `style` attribute do not conflict.

The result of two `style:` directives of one element whose CSS names are equal (property names that differ only in case) is implementation-defined (Annex E).

## Static semantics: unused selectors {#sec-style-directive-css}

- [[req:style.css]] For the detection of unused CSS selectors ([[ref:sec-styling]]), an element with a `style:` directive MUST be considered as possibly having any value of the `style` attribute, so that a scoped attribute selector on `style` (such as `[style]` or `[style*="color"]`) that matches the element otherwise is not reported with `css_unused_selector`.

## Runtime semantics: client {#sec-style-directive-runtime}

The `style:` directives of an element are combined with its `style` attribute ([[ref:sec-style-attribute]]), or with the `style` property of the merged object when the element has spread attributes ([[ref:sec-spread-attributes]]).

A directive value v is **absent** if v is `undefined`, `null` or the empty String. An Object is never absent, even if its String is empty: `style:--x={[]}` sets the custom property `--x` to the empty value.

### StyleDeclarations ( base, directives ) {#sec-styledeclarations}

base is the value of the `style` attribute, or null if the element has no `style` attribute; directives is the List of (CSS name, value, important) triples of the element's `style:` directives in source order.

```algorithm
StyleDeclarations(base, directives)
1. Let reserved be the List of the CSS names of directives.
2. Let declarations be a new empty List.
3. If ToBoolean(base) is true, then for each declaration d of the CSS declaration list ? ToString(base) (comments removed), in order:
   a. Let n be the property name of d, converted to ASCII lowercase unless it starts with `--`.
   b. If reserved does not contain n, append d to declarations.
4. For each (name, value, important) of directives whose important is false, in order: if value is not absent, append the declaration of name with value ? StyleDirectiveString(value) to declarations.
5. For each (name, value, important) of directives whose important is true, in order: if value is not absent, append the declaration of name with value ? StyleDirectiveString(value) and the `!important` priority to declarations.
6. Return declarations.
```

StyleDirectiveString(value) is ? ToString(value) when value is not an Object. When value is an Object, it is implementation-defined whether it is ? ToString(value) or ? ToString(? ToPrimitive(value)) (Annex E); the two differ only for an object whose `valueOf` and `toString` methods return different values.

The inline style of the element is the result of parsing the declarations as a CSS declaration block (as by setting `cssText`).

The requirements below apply to directive values whose String is a valid value of the directive's property ([[ref:sec-style-directive-invalid]]).

- [[req:style.set]] A `style:` directive whose value is not absent MUST set the property named by its CSS name in the element's inline style to the value converted to a String (for example `style:opacity={0.5}` sets `opacity` to `0.5`).
- [[req:style.absent]] A `style:` directive whose value is `undefined`, `null` or the empty String MUST NOT set the property; when the value becomes absent on update, the property MUST be removed from the inline style. Other falsy values are not absent: `style:opacity={0}` sets `opacity` to `0`.
- [[req:style.important]] A `style:` directive with the `important` modifier MUST set its property with the `important` priority.
- [[req:style.custom-property]] A `style:` directive whose property name starts with `--` MUST set the custom property with that exact name (its case is preserved).
- [[req:style.name.case]] For a property name that does not start with `--`, the case of the property name MUST NOT matter (`style:Background-Color` sets `background-color`).
- [[req:style.precedence]] A `style:` directive MUST take precedence over the `style` attribute, whatever their relative order in the start tag: every declaration of the `style` attribute whose property has the directive's CSS name is discarded, including declarations with the `!important` priority, and including when the directive's value is absent. The other declarations of the `style` attribute are kept.
- [[req:style.update]] When the value of a `style:` directive changes, its property MUST be updated (set, or removed if the value is absent); when the value of the `style` attribute changes, the inline style MUST be recomputed with StyleDeclarations from the new value and the current directive values. Two cases are implementation-defined (Annex E): whether a value that is an Object mutated in place counts as changed, and the result of an update of a directive whose property overlaps another declaration ([[ref:sec-style-directive-overlap]]).
- [[req:style.no-attribute]] After mounting, an element with `style:` directives MUST NOT have a `style` attribute if StyleDeclarations(base, directives) is empty, whether or not the element has a `style` attribute (as in `<i style="" style:color={null}>` or `<b style={null} style:color={null}>`).
- [[req:style.spread]] On an element with spread attributes, the base MUST be the `style` property of the merged object, and the directives MUST be applied on top of it as above, on mount and whenever the merged object is recomputed.
- [[req:style.svelte-element]] `style:` directives on `<svelte:element>` MUST apply to the element it renders.

> NOTE: The declarations of the attribute are those of a CSS declaration list ([CSS Syntax](https://www.w3.org/TR/css-syntax-3/#parse-list-of-declarations)): a semicolon inside a `[]`, `{}` or `()` block, or inside a string (also after an escaped quote), does not end a declaration. The reference implementation ends a declaration at a semicolon inside a `[]` or `{}` block or after an escaped quote, and loses the declarations that follow when the element has `style:` directives; this is a defect ([[ref:sec-annex-f-style-split]]), and the test `14-element-directives/style-precedence-declaration-list-blocks` is an expected failure. Comments are removed by CSS Syntax only outside strings and `url` tokens: `/*` inside a string (`--x: "/* a */"`) or an unquoted `url(...)` starts no comment. With `style:` directives, the reference removes every text from `/*` to the next `*/` before it splits the attribute, also inside strings and `url` tokens, so the value of such a declaration changes, and a pair that spans two strings removes the declarations between them; this is a defect ([[ref:sec-annex-f-style-comment]]), and the test `14-element-directives/style-precedence-comment-in-string` is an expected failure. It does not find the end of a comment that contains a line break, so the declaration after such a comment is kept although a directive replaces it; this is a defect ([[ref:sec-annex-f-style-comment-line-feed]]), and the test `14-element-directives/style-precedence-comment-line-feed` is an expected failure.

The text of the resulting `style` attribute (the order of declarations, white space, separators), the parsing of a `style` attribute value that is not a well-formed declaration list, and whether an empty `style` attribute remains when all declarations are removed after an update, are implementation-defined (Annex E).

How many times, and when, the value of a `style:` directive is evaluated is implementation-defined, except as required by [[ref:style.update]] (Annex E); the reference evaluates each directive value only when a signal it read changes.

> NOTE: When the value of a directive for a custom property changes to an Object whose String is empty, the reference removes the property, although it sets the property to the empty value on mount and in server rendering. This is a defect ([[ref:sec-annex-f-style-empty-object]]); the test `14-element-directives/style-empty-object-update` is an expected failure.

### Shorthand and longhand properties {#sec-style-directive-overlap}

Two properties **overlap** if one is a shorthand property that sets the other, or if both are shorthand properties that set a common longhand property ([CSS Cascade, shorthand properties](https://www.w3.org/TR/css-cascade-4/#shorthand)), as `border` and `border-color` do. StyleDeclarations compares names only, so a declaration of the `style` attribute whose property overlaps the CSS name of a directive is kept. After mounting and in server rendering, the result is that of parsing all the declarations, in the order of StyleDeclarations, as one CSS declaration block.

When the value of a `style:` directive changes and its property overlaps the property of a declaration of the `style` attribute or of another `style:` directive of the element, the values of the longhand properties that they have in common are implementation-defined (Annex E), until the `style` attribute changes.

> NOTE: The reference sets or removes the single property of the directive. For `<p style="border-color: red" style:border={v}>`, a change of `v` from `'1px solid blue'` to null therefore removes `border-color` as well, while the element has `border-color: red` when it is mounted with `v` null.

### Values that are not valid for the property {#sec-style-directive-invalid}

The result of a `style:` directive whose value, converted to a String, is not a valid value for its property, or contains declaration-list syntax (`;`, `!important`, an unbalanced quote, parenthesis or comment), is implementation-defined, on mount, on update and in server rendering (Annex E).

> NOTE: On mount and in server rendering, the reference pastes the value into the text of the declaration list, so `style:color={'red; background: blue'}` also sets `background`, and an invalid value is dropped by the CSS parser. On update it sets the single property with `setProperty`, which ignores an invalid value, so the previous value of the property stays: with `style:color={on ? 'red' : false}`, the element has no `color` on mount with `on` false, but keeps `color: red` after `on` changes to true and back to false.

> NOTE: `style:` directives on `<svelte:window>`, `<svelte:document>` and `<svelte:body>` are accepted by the reference and have no effect; this is implementation-defined (Annex E).

## Runtime semantics: server {#sec-style-directive-server}

- [[req:style.server]] Server rendering MUST serialize the `style` attribute of an element with `style:` directives so that parsing its value as a CSS declaration block yields the declarations of StyleDeclarations(base, directives), escaped as an attribute value, and MUST omit the attribute when there is no declaration.

> NOTE: On an element with a spread attribute, the server output of the reference has no `!important` for a directive with the `important` modifier. This is a defect ([[ref:sec-annex-f-style-important-spread]]); the test `14-element-directives/style-important-spread` is an expected failure in server mode.

## Runtime semantics: hydration {#sec-style-directive-hydration}

- [[req:style.hydrate]] After hydration, the inline style of the element MUST be as on the client, and later changes MUST update it as on the client.
