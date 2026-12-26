---
id: sec-attributes
title: Attributes
---

## Syntax {#sec-attributes-syntax}

```grammar
StartTag ::= (_ StartTagItem)* _
StartTagItem ::= StartTagComment / AttachTag / SpreadAttribute / Directive / Attribute
StartTagComment ::= "//" [^\n]* / "/*" (!"*/" .)* "*/"?
Attribute ::= AttributeShorthand / !"{" AttributeName _ ("=" _ AttributeValue / !["'])
AttributeShorthand ::= "{" _ Identifier _ "}"
AttributeName ::= [^\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}/>"'=]+
SpreadAttribute ::= "{" _ "..." @Expression _ "}"
```

`StartTag` matches the part of a start tag between the tag name and the closing `/>` or `>`: a sequence of attributes, spread attributes, directives ([[ref:sec-directives]]), attachments ([[ref:sec-attach-tag]]) and JavaScript comments, separated by optional white space. Each element production matches `<` and the tag name itself, so that it can capture the name for its end tag, and then uses `StartTag`. The top-level `script` and `style` elements use a restricted attribute syntax ([[ref:sec-source-text]]).

- [[req:attr.syntax.separator]] Attributes MUST be accepted without white space between them when the first one ends with a quote, or with the `}` of a shorthand, a spread or another attribute in braces (for example `<div a="1"b="2">` and `<div {a}b="2">`). The `}` of an expression tag in an unquoted value does not end the attribute ([[ref:attr.value.unquoted]]): `<div a={x}{y}>` has one attribute, and `<div a={x}b="2">` is a syntax error (`expected_token`).
- [[req:attr.syntax.comments]] JavaScript line comments (`//` up to the end of the line) and block comments (`/*` up to `*/`) MUST be accepted between attributes and ignored.
- [[req:attr.syntax.name]] An attribute name MUST extend up to the first white space code point, `/`, `>`, `"`, `'` or `=`. Any other code points, including `<`, `` ` `` and `,`, are part of the name (subject to [[ref:attr.name.invalid]]).
- [[req:attr.syntax.equals-whitespace]] White space MAY surround the `=` between an attribute name and its value.
- [[req:attr.syntax.quote-without-equals]] An attribute name followed (after optional white space) by `"` or `'` is a syntax error (compile error `expected_token`).
- [[req:attr.syntax.directive-precedence]] A name of the form *prefix*`:`*name* where *prefix* is a directive prefix is a directive ([[ref:sec-directives]]); a name with any other prefix before `:` is an attribute.

An **attribute** is a `Attribute` match. Its **name** is the `AttributeName` match, or the identifier of an `AttributeShorthand`. Its **value** is one of:

- **true**, if there is no `=` and value (a **boolean attribute**);
- an **expression value**, if the value is a single unquoted `AttributeValueExpression`, or an `AttributeShorthand` (whose expression is the identifier);
- otherwise a list of **chunks**, each a text chunk (a maximal run of text, decoded with DecodeCharacterReferences(raw, true), [[ref:sec-decodecharacterreferences]]) or an expression chunk. A quoted value with nothing between the quotes is a list with a single empty text chunk.

The value `"/" &">"` (an unquoted value that is just `/` immediately followed by `>`) is a single text chunk `/`; the following `>` ends the start tag, which is then not self-closing.

- [[req:attr.syntax.shorthand]] `{name}` MUST be equivalent to `name={name}`.
- [[req:attr.syntax.shorthand-invalid]] It is a syntax error (compile error `attribute_empty_shorthand`) if `{` in a start tag is not followed (after optional white space) by `...`, `@attach` or an identifier; a reserved word as the identifier is the compile error `unexpected_reserved_word`; an identifier that is not followed (after optional white space) by `}` (for example `{a.b}` or `{a` followed by `>`) is the compile error `expected_token` ([[ref:markup.error.expected-token]]).
- [[req:attr.syntax.spread]] `{...expression}` MUST be a spread attribute.

## Attribute values {#sec-attribute-values}

```grammar
AttributeValue ::= "/" &">"
  / "\"" (AttributeValueExpression / [^"{])* "\""
  / "'" (AttributeValueExpression / [^'{])* "'"
  / (AttributeValueExpression / !AttributeValueUnquotedEnd [^{])+ !"{"
AttributeValueUnquotedEnd ::= "/>" / [\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}"'=<>`]
AttributeValueExpression ::= "{" _ @Expression _ "}"
```

- [[req:attr.value.quoted]] A quoted value MUST extend to the next occurrence of the same quote outside an expression chunk; it may contain white space, `<`, `>`, `=` and the other quote.
- [[req:attr.value.unquoted]] An unquoted value MUST extend up to (not including) the first white space code point, `"`, `'`, `=`, `<`, `>`, `` ` ``, or `/>`, outside expression chunks.
- [[req:attr.value.slash]] For `name=/>` the value MUST be the text `/` and the start tag MUST end at `>` without being self-closing.
- [[req:attr.value.empty-unquoted]] An `=` followed by no value (for example `<div a=>`) is a syntax error (compile error `expected_attribute_value`).
- [[req:attr.value.expression]] `{` inside a value MUST start an expression chunk, whose expression extends to its matching `}`.
- [[req:attr.value.block]] It is a compile error with code `block_invalid_placement` if an expression chunk starts with `{#`, and with code `tag_invalid_placement` if it starts with `{@`.
- [[req:attr.value.eof]] A value that is not terminated before the end of the source text is a syntax error (compile error `unexpected_eof`, except where [[ref:markup.error.unexpected-eof]] gives precedence to another code).

## Static semantics: early errors {#sec-attributes-early-errors}

- [[req:attr.duplicate]] It is a compile error with code `attribute_duplicate` if two attributes of the same element have the same name (compared case-sensitively). For this purpose a `bind:` directive counts as an attribute with the directive's name, and `class:` and `style:` directives are compared only with directives of the same kind; spread attributes and other directives are not considered. The name `this` is exempt, for attributes and `bind:` directives and also for `class:this` and `style:this` directives: an element may have several of each.
- [[req:attr.name.invalid]] It is a compile error with code `attribute_invalid_name` if the name of an attribute of a regular element or `svelte:element` starts with an ASCII digit, `-` or `.`, or contains any of `^ $ @ % & # ? ! | ( ) [ ] { } * + ~ ;`.
- [[req:attr.unquoted-sequence]] In runes mode, it is a compile error with code `attribute_unquoted_sequence` if an unquoted attribute value of a regular element, `svelte:element` or component consists of more than one chunk (for example `a=b{c}` or `a={b}{c}`). The `this` attribute of `svelte:element` is not checked by this requirement. In legacy mode such values are allowed.
- [[req:attr.sequence-expression]] In runes mode, it is a compile error with code `attribute_invalid_sequence_expression` if the value of an attribute of a regular element or `svelte:element` is an expression value, or a quoted value that consists of exactly one expression chunk, and its expression is an unparenthesized sequence expression (for example `a={x, y}` or `a="{x, y}"`). An expression chunk of a value with several chunks is not checked (`a="x{y, z}"` is accepted), and neither is the `this` attribute of `svelte:element` (`this={x, y}` is accepted).

Event handler attributes (names starting with `on`) have additional rules ([[ref:sec-event-attributes]]).

## Static semantics: warnings {#sec-attributes-warnings}

The warnings `attribute_invalid_property_name` and `attribute_avoid_is` are not emitted in a component with a custom renderer ([[ref:renderer.static.no-attribute-name-warnings]]).

- [[req:attr.warning.illegal-colon]] The compiler MUST emit the warning `attribute_illegal_colon` for an attribute of a regular element, `svelte:element`, a component, `svelte:component` or `svelte:self` whose name contains `:` and does not start with `xmlns:`, `xlink:` or `xml:`.
- [[req:attr.warning.property-name]] The compiler MUST emit the warning `attribute_invalid_property_name` for an attribute named `className` or `htmlFor` of a regular element or `svelte:element`.
- [[req:attr.warning.avoid-is]] The compiler MUST emit the warning `attribute_avoid_is` for an attribute named `is` of a regular element or `svelte:element`.
- [[req:attr.warning.quoted]] In runes mode, the compiler MUST emit the warning `attribute_quoted` for a quoted attribute value consisting of a single expression chunk (for example `a="{x}"`) on a component, `svelte:component`, `svelte:self` or a custom element (a regular element whose name contains `-` or that has an `is` attribute). On other regular elements a quoted single expression causes no warning; it is equivalent to the unquoted form, except in a `class` attribute, whose quoted value is not converted with Clsx ([[ref:attr.class.quoted-expression]]).

> NOTE: For components and custom elements, `a="{x}"` passes the value converted to a String, which in a future version will differ from `a={x}`.
