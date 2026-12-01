---
id: sec-source-text-processing
title: Source text processing
---

## Source text and encoding {#sec-source-text-encoding}

The source text of a compilation unit is a sequence of Unicode code points, given to the compiler as an ECMAScript String value (a sequence of UTF-16 code units, which is interpreted as code points as in ECMA-262 [6.1.4](https://tc39.es/ecma262/#sec-ecmascript-language-types-string-type)). How a file is decoded into a source text (its character encoding) is outside the scope of this document; tools conventionally decode files as UTF-8.

Positions in a source text, and therefore the spans of constructs in diagnostics, are code point offsets into the source text after step 1 of [[ref:sec-preprocesscomponentsource]] ([[ref:sec-grammar-notation-semantics]]). How an implementation reports positions (code point or code unit offsets, line and column numbers) is implementation-defined.

## Preprocessing {#sec-source-preprocessing}

Before a component is matched by the grammar, its source text is preprocessed by [[ref:sec-preprocesscomponentsource]]. Before a Svelte module is parsed, a leading byte order mark is removed in the same way (step 1 only).

### PreprocessComponentSource ( text ) {#sec-preprocesscomponentsource}

```algorithm
PreprocessComponentSource(text)
1. If text is not empty and its first code point is U+FEFF (ZERO WIDTH NO-BREAK SPACE, the byte order mark), then
   a. Set text to text without its first code point.
2. Let S be text.
3. While S is not empty and the last code point of S is a WhiteSpace or LineTerminator code point (ECMA-262 12.2 and 12.3), remove the last code point of S.
4. Return the Record { [[Text]]: text, [[Source]]: S }.
```

The grammar is matched against [[Source]] ([[ref:sec-grammar-notation-goal]]). [[Text]] is the text over which the TypeScript parameter is computed ([[ref:sec-istypescriptsource]]) and to which all positions refer.

- [[req:source.bom.leading]] A single U+FEFF at the start of the source text of a component MUST be ignored: it is not part of the template and produces no text node.
- [[req:source.bom.module]] A single U+FEFF at the start of the source text of a Svelte module MUST be ignored.
- [[req:source.bom.not-elsewhere]] A U+FEFF that is not the first code point of the source text MUST NOT be removed by preprocessing; in a text of the template it is character data like any other code point.
- [[req:source.trailing-whitespace]] Trailing WhiteSpace and LineTerminator code points of a component's source text MUST be ignored. This includes code points such as U+00A0 (NO-BREAK SPACE) and U+3000 that are not white space in HTML: a component whose source text ends in U+00A0 after its last element produces no text node for it.

> NOTE: Step 3 is `String.prototype.trimEnd`. Removing trailing white space is not the same as the whitespace handling of the template ([[ref:sec-markup]]), which applies to white space inside the template and only to HTML white space.

## The TypeScript parameter {#sec-typescript-parameter}

The grammar has one parameter, [TS] ([[ref:sec-external-nonterminals]]). When [TS] is true, the external nonterminals that parse JavaScript (the scripts, and every expression and pattern of the template) additionally accept TypeScript syntax. For a component, [TS] is the result of IsTypeScriptSource([[Text]]) where [[Text]] is the field of PreprocessComponentSource(source text).

[TS] is a property of the raw text of the whole component. It is not an attribute of a particular `script` element: when [TS] is true, both scripts and the template are parsed with TypeScript syntax, and when it is false, none of them is.

### IsTypeScriptSource ( text ) {#sec-istypescriptsource}

Let *R* be the following regular expression (ECMA-262 [22.2](https://tc39.es/ecma262/#sec-regexp-regular-expression-objects) syntax, with the `g` flag and without the `u`, `i`, `m` or `s` flags):

```js
/<!--[^]*?-->|<script\s+(?:[^>]*|(?:[^=>'"/]+=(?:"[^"]*"|'[^']*'|[^>\s]+)\s+)*)lang=(["'])?([^"' >]+)\1[^>]*>/g
```

```algorithm
IsTypeScriptSource(text)
1. Let lastIndex be 0.
2. Repeat,
   a. Let m be the first match of R in text that starts at or after lastIndex, found as RegExpBuiltinExec does for a global regular expression whose lastIndex property is lastIndex.
   b. If m is failure, return false.
   c. Set lastIndex to the end index of m.
   d. If the second code unit of the matched substring of m is "s", then
      i. Return true if the substring captured by the second capturing group of m is exactly "ts", and false otherwise.
```

The first alternative of *R* matches an HTML comment; its purpose is to skip `script` start tags inside comments. The second alternative matches the text of a start tag that begins with `<script` followed by white space and contains `lang=` followed by an optionally quoted value. Only the first such match that is not inside a comment counts.

- [[req:source.ts.lang-attribute]] A component whose instance or module `script` element has the attribute `lang="ts"`, `lang='ts'` or `lang=ts` (and no earlier match of *R* decides otherwise) MUST be parsed with [TS] true: TypeScript syntax in its scripts and in its template expressions is accepted.
- [[req:source.ts.other-values]] A `lang` value other than exactly `ts` (for example `typescript`, `TS` or `js`) MUST give [TS] false; TypeScript-only syntax in such a component is then a syntax error with code `js_parse_error`.
- [[req:source.ts.first-match]] Only the first match of *R* outside HTML comments decides [TS]. For example, a component whose first script is `<script lang="js">` and whose module script is `<script module lang="ts">` has [TS] false.
- [[req:source.ts.comment]] A `<script lang="ts">` start tag that occurs inside an HTML comment (`<!-- ... -->`) MUST NOT make [TS] true.
- [[req:source.ts.raw-text]] [TS] is computed over the raw text: a match of *R* anywhere in the text decides [TS], including inside a JavaScript string literal, inside an expression tag, in a nested (non-top-level) `script` element, or in an attribute whose name merely ends in `lang` (such as `data-lang="ts"`).
- [[req:source.ts.case-sensitive]] The match is case-sensitive: `<SCRIPT lang="ts">` does not make [TS] true.

> NOTE: These rules reproduce the reference implementation's detection exactly. They are deliberately textual so that a tool can decide [TS] without parsing. Authors should write `lang="ts"` on the first `script` element and avoid the text `<script` followed by white space elsewhere.

> NOTE: When a component fails to parse with code `js_parse_error` or `expected_token` and [TS] is false, the reference implementation re-parses it with [TS] true and, if that succeeds, adds a hint to the error message. The code is unchanged ([[ref:sec-grammar-notation-syntax-errors]]).

For a Svelte module, see [[ref:sec-svelte-modules]]: the module entry point always parses JavaScript.
