---
id: sec-lexical-conventions
title: Lexical conventions
---

This clause defines the predefined nonterminals `_`, `__` and `Identifier`, which every chapter uses, and the line terminators. Lexical conventions of embedded JavaScript and CSS are those of ECMA-262 and CSS Syntax.

## White space {#sec-white-space}

### Syntax {#sec-white-space-syntax}

```grammar
_ ::= [\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}]*
__ ::= [\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}]+
```

`_` matches optional white space and `__` matches required white space. A **white space code point** is a code point in the class of these productions, which is the union of the ECMAScript [WhiteSpace](https://tc39.es/ecma262/2025/#sec-white-space) and [LineTerminator](https://tc39.es/ecma262/2025/#sec-line-terminators) code points (the code points matched by `\s` in an ECMAScript regular expression):

| Code points | Name |
|---|---|
| U+0009 | CHARACTER TABULATION |
| U+000A | LINE FEED |
| U+000B | LINE TABULATION |
| U+000C | FORM FEED |
| U+000D | CARRIAGE RETURN |
| U+0020 | SPACE |
| U+00A0 | NO-BREAK SPACE |
| U+1680 | OGHAM SPACE MARK |
| U+2000 to U+200A | EN QUAD to HAIR SPACE |
| U+2028 | LINE SEPARATOR |
| U+2029 | PARAGRAPH SEPARATOR |
| U+202F | NARROW NO-BREAK SPACE |
| U+205F | MEDIUM MATHEMATICAL SPACE |
| U+3000 | IDEOGRAPHIC SPACE |
| U+FEFF | ZERO WIDTH NO-BREAK SPACE |

> NOTE: This set is larger than HTML's [ASCII whitespace](https://infra.spec.whatwg.org/#ascii-whitespace) (U+0009, U+000A, U+000C, U+000D, U+0020). Inside tags, blocks and start tags, a component may therefore be separated by, for example, U+00A0 or U+3000 where HTML would require ASCII whitespace. White space in text content is not governed by `_` and `__`; it is part of the text ([[ref:sec-markup]]).

> NOTE: The set is fixed: it does not depend on the Unicode version. In particular U+180E MONGOLIAN VOWEL SEPARATOR, U+200B ZERO WIDTH SPACE and U+0085 NEXT LINE are not white space code points.

Wherever a production uses `_` or `__`:

- [[req:notation.ws.ascii]] U+0009, U+000A, U+000B, U+000C, U+000D and U+0020 MUST be accepted as white space.
- [[req:notation.ws.nbsp]] U+00A0 MUST be accepted as white space.
- [[req:notation.ws.ogham]] U+1680 MUST be accepted as white space.
- [[req:notation.ws.general-punctuation-spaces]] Each of U+2000 to U+200A MUST be accepted as white space.
- [[req:notation.ws.line-separators]] U+2028 and U+2029 MUST be accepted as white space.
- [[req:notation.ws.narrow-nbsp]] U+202F MUST be accepted as white space.
- [[req:notation.ws.math-space]] U+205F MUST be accepted as white space.
- [[req:notation.ws.ideographic-space]] U+3000 MUST be accepted as white space.
- [[req:notation.ws.bom]] U+FEFF MUST be accepted as white space.
- [[req:notation.ws.not-other]] No other code point is white space: where `__` is required, a code point outside the class (such as U+200B, U+0085 or U+180E) does not satisfy it.
- [[req:notation.ws.in-tags]] The white space code points are the same in every production that uses `_` or `__`: between the parts of a tag, and also between the name, attributes, `=` and value of a start tag, before the `>` or `/>` of a start tag, before the `>` of an end tag (including `</script>` and `</style>`), and in the start tag of a `script` element whose `lang` attribute sets [TS] ([[ref:sec-external-nonterminals-ts]]). For example `<p　class="a">x</p　>`, with U+3000 IDEOGRAPHIC SPACE, is the same as `<p class="a">x</p >`.
- [[req:notation.ws.optional]] Where a production uses `_`, any number of white space code points, including none, MAY appear, and their presence and number do not change the meaning of the construct, provided that the parts around them match the same text (white space that separates two tokens, as in `<p a b>`, cannot be removed) and except where an early error of the construct forbids white space at that position. The parse parameter [TS] is computed from the source text and can depend on this white space ([[ref:source.ts.lang-attribute]], [[ref:source.ts.no-space-after-equals]]). For example `{#if x}` and `{#if  x  }` are the same tag, and so are `{/if}` and `{ /if }`.

> NOTE: The grammar of tags allows white space between `{` and the `#`, `:` or `@` that follows it, but several constructs forbid it with the early error `block_unexpected_character`. In runes mode, white space after `{` is rejected before `#if`, `:else if`, `#each`, `#key`, `#await`, `:then`, `:catch`, `#snippet`, `@html`, `@render`, `@const` and `@debug`; it remains allowed before `:else`, before `/` of a closing tag, and before `@attach` in a start tag. In legacy mode it is rejected only before `#each` and `@render`. The clauses of these constructs ([[ref:sec-control-flow]], [[ref:sec-template-tags]]) define the early errors. Such early errors restrict where `_` may be non-empty; they do not change the set of white space code points.
- [[req:notation.ws.line-terminators-in-tags]] Line terminators are white space like any other: a tag or start tag MAY span several lines wherever its production uses `_` or `__`.

### Syntax errors {#sec-white-space-syntax-errors}

When a production requires `__` at a position whose code point is not a white space code point, or that is at the end of the input, the syntax error code is `expected_whitespace` (unless the clause of the construct specifies another code), as stated by [[ref:notation.syntax-error.expected-whitespace]].

## Line terminators {#sec-line-terminators}

The **line terminators** are the ECMAScript [LineTerminator](https://tc39.es/ecma262/2025/#sec-line-terminators) code points:

<!-- grammar: informative -->

```grammar
LineTerminator ::= [\n\r\u{2028}\u{2029}]
```

Line terminators are white space code points. The grammar does not distinguish them from other white space; this production is informative and is used only in prose (for example by the clauses that define how text is trimmed). The pair U+000D U+000A is two line terminators for the grammar.

## Identifiers {#sec-identifier}

### Syntax {#sec-identifier-syntax}

```grammar
Identifier ::= !(IdentifierReservedWord !IdentifierPart) IdentifierStart IdentifierPart*
IdentifierStart ::= @UnicodeIDStart / "$" / "_"
IdentifierPart ::= @UnicodeIDContinue / "$" / "\u{200C}" / "\u{200D}"
IdentifierReservedWord ::= "arguments" / "await" / "break" / "case" / "catch" / "class" / "const"
  / "continue" / "debugger" / "default" / "delete" / "do" / "else" / "enum" / "eval" / "export"
  / "extends" / "false" / "finally" / "for" / "function" / "if" / "implements" / "import"
  / "instanceof" / "interface" / "in" / "let" / "new" / "null" / "package" / "private"
  / "protected" / "public" / "return" / "static" / "super" / "switch" / "this" / "throw" / "true"
  / "try" / "typeof" / "var" / "void" / "while" / "with" / "yield"
```

`Identifier` is used where the template names a binding outside of an embedded ECMAScript expression: the index of an each block, the name of a snippet, the shorthand attribute `{name}`, and an identifier pattern ([[ref:sec-external-pattern]]). It matches an ECMAScript [IdentifierName](https://tc39.es/ecma262/2025/#prod-IdentifierName) written without escape sequences that is not one of the 48 **template reserved words** listed in `IdentifierReservedWord`.

The template reserved words are the ECMAScript reserved words and strict mode reserved words, plus `arguments` and `eval`. They do not include the contextual keywords that ECMAScript permits as identifiers, such as `as`, `async`, `from`, `get`, `of`, `set`, `target` and `meta`, nor `undefined`, `NaN` and `Infinity`.

> NOTE: `"in"` is listed after `"instanceof"` and `"interface"` because choice is ordered. The negative lookahead `!IdentifierPart` makes the test apply to the whole name: `inx` and `iffy` are identifiers.

The **string value** of an identifier is the sequence of code points it matched. Identifiers are case-sensitive.

- [[req:notation.identifier.start]] An identifier MUST be accepted if it starts with a code point with the Unicode property `ID_Start`, with `$`, or with `_`.
- [[req:notation.identifier.part]] An identifier MUST be accepted if each of its subsequent code points has the property `ID_Continue`, or is `$`, U+200C ZERO WIDTH NON-JOINER or U+200D ZERO WIDTH JOINER.
- [[req:notation.identifier.supplementary]] Code points outside the Basic Multilingual Plane with the required properties (for example U+1D465 MATHEMATICAL ITALIC SMALL X) MUST be accepted.
- [[req:notation.identifier.no-escapes]] Unicode escape sequences (`\u0061`, `\u{61}`) MUST NOT be recognized in an identifier.
- [[req:notation.identifier.reserved]] A template reserved word MUST NOT be accepted as an identifier.
- [[req:notation.identifier.reserved-prefix]] A name of which a template reserved word is a proper prefix and that is not itself a template reserved word (for example `inx`, `iffy`, `classes`, but not `instanceof` or `interface`) MUST be accepted.
- [[req:notation.identifier.contextual]] The names `as`, `async`, `from`, `get`, `of`, `set`, `undefined`, `NaN` and `Infinity` MUST be accepted as identifiers.
- [[req:notation.identifier.case-sensitive]] Reserved words are compared case-sensitively: `If`, `NULL` and `True` MUST be accepted as identifiers.

### Syntax errors {#sec-identifier-syntax-errors}

Where a production requires `Identifier`, and unless the clause of the construct specifies another code:

- [[req:notation.identifier.error-expected]] if no `IdentifierStart` matches at the position (for example the next code point is a digit or `\`), the syntax error code is `expected_identifier`;
- [[req:notation.identifier.error-reserved]] if `IdentifierStart IdentifierPart*` matches a template reserved word at the position, the syntax error code is `unexpected_reserved_word`.

> NOTE: The shorthand attribute is an example of a construct that specifies another code: `<div {1}>` is rejected with `attribute_empty_shorthand` ([[ref:sec-markup]]), while `<div {if}>` is rejected with `unexpected_reserved_word`.
