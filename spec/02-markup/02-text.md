---
id: sec-text
title: Text
---

## Syntax {#sec-text-syntax}

```grammar
Text ::= [^<{]+
```

A `Text` match is the longest run of code points that contains neither `<` nor `{`. Its **raw value** is the matched source text; its **value** is DecodeCharacterReferences(raw value, false).

- [[req:text.syntax.delimiters]] The code points `<` and `{` cannot appear literally in text: `<` always starts a tag or comment and `{` always starts a tag or block. A literal `<` or `{` is written as a character reference (for example `&lt;` and `&#123;`) or as an expression tag (for example `{'{'}`). The code points `>` and `}` may appear literally in text.

> NOTE: `a < b` is rejected: `<` followed by white space starts an element whose name is empty, which is the early error `tag_invalid_name` ([[ref:sec-element-names]]).

## Character references {#sec-character-references}

The values of `Text` matches, of the text parts of attribute values ([[ref:sec-attribute-values]]) and of the text parts of `textarea` content ([[ref:sec-raw-text-elements]]) are subject to character reference decoding. The raw text of nested `script` and `style` elements, the data of comments, and the text inside expressions are not.

### DecodeCharacterReferences ( raw, inAttribute ) {#sec-decodecharacterreferences}

The **named character reference table** is the table of named character references of the [HTML standard](https://html.spec.whatwg.org/multipage/named-characters.html#named-character-references): each name (with its trailing `;`, and, for the legacy names that the HTML standard also lists without `;`, without it) maps to its replacement, which has one or two code points.

```algorithm
DecodeCharacterReferences(raw, inAttribute)
1. Let result be the empty String and let i be 0.
2. Repeat, while i < the length of raw:
   a. If raw[i] is not `&`, append raw[i] to result, set i to i + 1, and continue.
   b. If the text of raw after i starts with `#`, then
      i. If it continues with `x` or `X` followed by one or more ASCII hex digits, let digits be the longest such run, let code be the value of digits in base 16, and let length be 2 + the length of digits.
      ii. Else if it continues with one or more ASCII digits, let digits be the longest such run, let code be the value of digits in base 10, and let length be 1 + the length of digits.
      iii. Else, append `&` to result, set i to i + 1, and continue.
      iv. If the code point after those digits is `;`, set length to length + 1.
   c. Else,
      i. Let name be the longest name of the named character reference table such that raw contains name immediately after position i and, if inAttribute is true and name does not end with `;`, the code point that follows name in raw (if any) is neither `=` nor an ASCII alphanumeric nor `_`.
      ii. If there is no such name, append `&` to result, set i to i + 1, and continue.
      iii. Let length be the length of name. If the replacement of name in the table has two code points, append both to result, set i to i + 1 + length, and continue. Otherwise, let code be the code point of the replacement.
   d. If code is 0, append `&` to result, set i to i + 1, and continue.
   e. Append the code point ValidateCharacterReference(code, inAttribute) to result.
   f. Set i to i + 1 + length.
3. Return result.
```

### ValidateCharacterReference ( code, inAttribute ) {#sec-validatecharacterreference}

```algorithm
ValidateCharacterReference(code, inAttribute)
1. If code is 10 and inAttribute is false, return 32.
2. If code < 128, return code.
3. If code ≤ 159, return the code point that the windows-1252 encoding maps the byte code to (for the five bytes 0x81, 0x8D, 0x8F, 0x90 and 0x9D, which windows-1252 leaves undefined, return code).
4. If code < 0xD800, return code.
5. If code ≤ 0xDFFF, return 0.
6. If code ≤ 0x10FFFF, return code.
7. Return 0.
```

- [[req:text.charref.named]] A named character reference in text MUST be replaced by the code point or the two code points it denotes (for example `&amp;` by `&`, `&nbsp;` by U+00A0 and `&NotEqualTilde;` by U+2242 U+0338), subject to ValidateCharacterReference.
- [[req:text.charref.named-without-semicolon]] A legacy named character reference without `;` (for example `&amp` or `&copy`) MUST be decoded in text even when it is immediately followed by an ASCII alphanumeric code point.
- [[req:text.charref.attribute-without-semicolon]] In an attribute value, a named character reference without `;` MUST NOT be decoded when it is immediately followed by `=` or by an ASCII alphanumeric code point or `_`.
- [[req:text.charref.decimal]] A decimal numeric character reference (`&#` digits, with or without `;`) MUST be replaced by the code point it denotes, subject to ValidateCharacterReference.
- [[req:text.charref.hex]] A hexadecimal numeric character reference (`&#x` or `&#X` hex digits, with or without `;`) MUST be replaced by the code point it denotes, subject to ValidateCharacterReference.
- [[req:text.charref.unknown]] An `&` that does not start a character reference as defined above (an unknown name, or `&#` or `&#x` without digits) MUST be kept literally.
- [[req:text.charref.attribute-line-feed]] In an attribute value, a character reference denoting U+000A LINE FEED MUST decode to U+000A.
- [[req:text.charref.windows-1252]] A numeric character reference with a value in the range 128 to 159 MUST decode to the windows-1252 code point for that byte (for example `&#128;` to U+20AC EURO SIGN).

> NOTE: The result of a numeric character reference with value 0, with a surrogate value, with a value above 0x10FFFF, or (in text) with value 10, and of the named reference `&NewLine;` in text, is implementation-defined (Annex E). The reference decodes these with ValidateCharacterReference when it renders on the server or sets a text value at runtime, but for static text it writes the raw source into the client template, so the host HTML parser decodes them instead (to U+FFFD, or keeping U+000A).
- [[req:text.charref.no-other-decoding]] Character references inside expression tags (for example in string literals), in comments, and in the raw text of nested `script` and `style` elements MUST NOT be decoded.

> NOTE: ValidateCharacterReference differs from the HTML standard: the HTML standard replaces surrogates and out-of-range values by U+FFFD, while the reference maps them to U+0000. This difference is listed in Annex E ([[ref:sec-annex-e-markup]]). The reference also maps most code points above U+2FFFF to U+0000 and uses only the first code point of the named references whose replacement has two; these are defects ([[ref:sec-annex-f-charref-planes]], [[ref:sec-annex-f-charref-two]]).

## Static semantics: warnings {#sec-text-warnings}

- [[req:text.warning.bidi]] The compiler MUST emit the warning `bidirectional_control_characters` for each maximal run of the code points U+202A–U+202E and U+2066–U+2069 in the value (after decoding) of a text node or of a text part of an attribute value of an element of a fragment. The attributes of the top-level `script` and `style` elements and of `svelte:options`, which are not nodes of a fragment, are not checked.
- [[req:text.warning.bidi-js]] The compiler MUST also emit the warning `bidirectional_control_characters` once for each JavaScript string literal, and once for each template literal element (by its cooked value), whose value contains one of these code points, in the instance script, in the module script and in the expressions of the markup, and in the source text of a Svelte module ([[ref:sec-svelte-modules]]). Regular expression literals are not checked.

> NOTE: The reference tests JavaScript string values with one shared regular expression that has the `g` flag, and keeps its `lastIndex` between tests (`Literal.js` and `TemplateElement.js`, added by sveltejs/svelte#15893, commit aa041a9e6; `Text.js` of the same commit does reset `lastIndex`). It therefore misses the warning for a string value when the previous tested string value contained one of the code points (in the same or in an earlier compilation of the process) and the code point is before the `lastIndex` left by that test. Compiling the same component twice can thus give different warnings (a template without text nodes does not reset the state). This is a defect of the reference; sveltejs/svelte#15893 intends a warning for "all occurrences rather than just the first" and for code points escaped in a literal or template literal.

> NOTE: The reference does not analyze import declarations and the patterns of each and await blocks, so it gives no warning for a module specifier or a default value there. This is a defect ([[ref:sec-annex-f-unvisited-nodes]]).

- [[req:text.warning.bidi-ignore]] For a text node of a fragment, the warning `bidirectional_control_characters` is suppressed when any comment that precedes the text node in the same fragment is a `svelte-ignore` comment ([[ref:sec-svelte-ignore]]) that lists that code. The usual suppression by `svelte-ignore` comments before an enclosing element or block applies as well.

## Static semantics: early errors {#sec-text-early-errors}

- [[req:html.text-placement]] It is a compile error with code `node_invalid_placement` if a text node whose value contains a code point other than U+0020, U+0009, U+000D and U+000A, or an expression tag, is a node of a fragment whose nearest enclosing regular element ([[ref:sec-content-restrictions]]) is one of `table`, `tbody`, `thead`, `tfoot`, `tr`, `colgroup`, `head`, `html` and `frameset`.

## Runtime semantics: client {#sec-text-runtime}

- [[req:text.runtime.node]] A text node of a fragment that remains after white space processing ([[ref:sec-whitespace]]) MUST produce one DOM `Text` node (or contribute to one, when it is adjacent to expression tags; see [[ref:sec-expression-tag-runtime]]) whose data is its value.

## Runtime semantics: server {#sec-text-server}

- [[req:text.server.escape]] Server rendering MUST serialize the value of a text node so that parsing the output as HTML yields the same text: at least `&` and `<` are escaped.

The HTML parser normalizes newlines (it reads U+000D, and U+000D followed by U+000A, as U+000A) and drops a line feed directly after a `pre` start tag. Whether server rendering protects a value from these two changes (for example by writing U+000D as `&#13;`, or by writing an extra line feed after the start tag of a `pre` element whose content starts with a line feed from an expression tag) is implementation-defined (Annex E); [[ref:text.server.escape]] does not cover these two changes. Hydration then repairs the text ([[ref:hydrate.text.repair]]). For `textarea`, see [[ref:html.textarea.server]].

> NOTE: The reference writes U+000D, and the leading line feed of an expression tag in `pre`, as they are, so the text parsed from its output differs from the client text until hydration: `{v}` with `v = 'a\rb'` is read as `a\nb`, and `<pre>{v}</pre>` with `v = '\nx'` as `x`. When the static content of a `pre` element starts with a line feed that is part of the content (a second line feed in the source, [[ref:markup.whitespace.pre-newline]]), it writes the line feed that the parser drops.
