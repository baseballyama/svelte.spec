---
id: sec-external-nonterminals
title: External nonterminals
---

An **external nonterminal**, written `@Name` in a production, delegates the recognition of part of a component to another language: ECMAScript (with TypeScript when the parse parameter [TS] is true), CSS, or a Unicode property. This clause defines every external nonterminal. No other external nonterminal may be used in the grammar.

## General conventions {#sec-external-nonterminals-conventions}

An external nonterminal `@Name` is a function of the source text *S* (after preprocessing, [[ref:sec-grammar-notation-goal]]), a position *i* in *S*, and the parse parameter [TS]. It either **fails** or **matches** *S*[*i*, *e*) for exactly one end position *e* ≥ *i*. Like every parsing expression it is deterministic and possessive: when the grammar backtracks over it, it is not retried with another end position.

Each external nonterminal `@Name` other than the Unicode ones is defined by an abstract operation External*Name*(*S*, *i*) (for example ExternalPattern for `@Pattern`); the Unicode externals are defined in [[ref:sec-external-unicode]]. The definitions below use the following terms.

### The ECMAScript parser {#sec-external-nonterminals-ecmascript-parser}

**The ECMAScript parser** is a parser for the ECMAScript 2025 syntactic grammar ([[ref:sec-normative-references-ecma262]]) with the *Module* goal symbol, so that all code is strict mode code and `await` is permitted at the top level. It detects the ECMA-262 early errors that are local to the text it parses. When [TS] is true it additionally accepts TypeScript syntax: type annotations, type assertions (`as`, `satisfies`), non-null assertions (`!`), generic type parameters and arguments, and type-only declarations.

- [[req:notation.external.module-goal]] Embedded ECMAScript MUST be parsed as strict mode code: syntax that is an early error only in strict mode code (for example a legacy octal literal `010`, or a `with` statement) is rejected with `js_parse_error`.

The exact set of TypeScript syntax accepted beyond what the conformance suite exercises is implementation-defined (Annex E).

> NOTE: The reference implementation uses acorn (`ecmaVersion: 16`, `sourceType: 'module'`) extended with `@sveltejs/acorn-typescript`.

### Parsing an Expression {#sec-external-nonterminals-parse-expression}

**Parsing an Expression at *i*** in a text *T* means:

1. Skip white space, line terminators and comments (ECMAScript *Comment*) starting at *i*.
2. Parse an ECMAScript `Expression[+In, ~Yield, +Await]` deterministically with one token of lookahead (cover grammars are refined as in ECMA-262), stopping before the first token that cannot continue the expression.

This **fails** if no complete expression can be parsed, if an early error is detected in the expression, or if the token immediately following the expression cannot be tokenized (for example an invalid code point such as `@`, or an unterminated string, template or comment). Otherwise its **result** is the expression (with parentheses retained) and its **end** is the larger of the end of the expression and the end of the last comment that occurs between the expression and the following token.

> NOTE: The token following an expression is examined but not consumed. Therefore `{x @}` is not well formed even though `x` is a complete expression: `@` is not an ECMAScript token.

### Bracket matching {#sec-bracket-matching}

**Bracket matching** from an opening bracket at position *i*, with a set of bracket pairs (by default `{}`, `()` and `[]`), is performed as follows. Scan forward from *i*, keeping a stack of open brackets:

1. A string literal delimited by `'`, `"` or `` ` `` is skipped; inside it a backslash escapes the next code point. Inside a template literal, `${` begins a nested bracket match with the default pairs. If the end of the text is reached before the closing delimiter, bracket matching fails with the syntax error code `unterminated_string_constant`.
2. An opening bracket is pushed on the stack.
3. A closing bracket pops the stack; if it is not the partner of the popped bracket, bracket matching fails with the syntax error code `expected_token`. If the stack becomes empty, bracket matching ends after this closing bracket.
4. If the end of the text is reached, bracket matching fails with the syntax error code `unexpected_eof`.

Comments and regular expression literals are **not** recognized by bracket matching. With the single pair `<>` (used by `@SnippetParameters`), a `>` immediately preceded by `=` is not a bracket.

- [[req:notation.external.bracket-matching.unterminated-string]] A string or template literal that is not closed before the end of the text during bracket matching MUST be rejected with `unterminated_string_constant`: `{#each xs as {a = "x}` and the same with a template literal are rejected with that code, while `{#each xs as [a` (no literal) is rejected with `unexpected_eof`.

## The parse parameter [TS] {#sec-external-nonterminals-ts}

The grammar has one parse parameter, [TS], which determines whether embedded ECMAScript may contain TypeScript syntax. It is a property of the raw source text of the whole component, computed before parsing by IsTypeScriptSource ([[ref:sec-typescript-parameter]]), and it is the same for every external nonterminal in the component. In short, [TS] is true when the text contains, outside HTML comments, a `script` start tag whose `lang` attribute has the value `ts`.

## External nonterminal @Expression {#sec-external-expression}

### ExternalExpression ( S, i ) {#sec-externalexpression}

```algorithm
ExternalExpression(S, i)
1. Parse an Expression at i in S. If this fails, fail.
2. Match S[i, end), where end is the end of the parse.
```

The **expression** of a match of `@Expression` is the result of the parse in step 1, not the matched text: the match also contains the white space and comments that precede the expression and the comments that follow it.

`@Expression` is used for expression tags in fragments and attribute values, the expressions of `{#if}`, `{:else if}`, `{#key}`, `{#await}`, `{@html}`, `{@render}`, `{@debug}`, `{@const}` (initializer) and `{@attach}`, spread attributes, and the key of an each block.

- [[req:notation.external.expression.comments]] Comments MAY appear before and after the expression; a comment MAY contain `}`. For example `{/* } */ 1}` and `{1 // }` followed by a line terminator and `}` are expression tags whose expression is `1`.
- [[req:notation.external.expression.sequence]] A comma expression is an Expression: `{a, b}` is an expression tag whose expression is the sequence `a, b`.
- [[req:notation.external.expression.next-token]] The token following the expression MUST be a valid ECMAScript token; otherwise the external fails (`{x @}` is rejected with `js_parse_error`).
- [[req:notation.external.expression.stops]] The expression ends before the first token that cannot continue it; a following `;` is not part of the expression, so `{x;}` is rejected (with `expected_token`, as the tag requires `}`).

> NOTE: The reference has a fast path for an identifier or an `a.b.c` member chain followed by optional white space and `}`; it is observably equivalent to the general rule.

## External nonterminal @EachBlockExpression {#sec-external-each-block-expression}

`@EachBlockExpression` is the collection expression of an each block ([[ref:sec-control-flow]]). It is read so that a following `as` clause is not consumed by a TypeScript `as` assertion, and so that `{#each items, i}` (without `as`) works. Let *i* be the position immediately after the white space that follows `#each`.

### ExternalEachBlockExpression ( S, i ) {#sec-externaleachblockexpression}

```algorithm
ExternalEachBlockExpression(S, i)
1. Let T be S.
2. Repeat,
   a. Parse an Expression at i in T. If this succeeds, let E be the expression and end its end, and exit the loop.
   b. Let p be the position at which parsing failed, and let k be p - 2.
   c. While k > i and T[k, k + 2) is not "as", set k to k - 1.
   d. If k ≤ i, fail.
   e. Set T to the prefix of S of length k (the text from k on is hidden).
3. Let j be the position after skipping white space from end in S. If S[j, j + 2) is "as", match S[i, j).
4. Remove the parentheses around E, if any. If E is a sequence expression, set E to its first operand and remove the parentheses around E, if any.
5. Let A be the outermost TypeScript `as` expression within E, in pre-order, whose end equals the end of E. If there is such an A, then
   a. Let k be the start of A's type annotation minus 2.
   b. While S[k, k + 2) is not "as", set k to k - 1.
   c. Match S[i, k).
6. Match S[i, end of E).
```

The **expression** of a match of `@EachBlockExpression` is E as it stands when the match is made, except that in step 5 it is E with A replaced by the operand of A (the expression before its `as`). It is not the matched text, which can contain white space and comments at its ends: in `{#each items as item}` step 3 matches `items` followed by a space, and the expression is the identifier `items`.

Parentheses that step 4 removes are not part of E, so the end of E is before the `)`. An expression in parentheses is an operand of its containing expression with its parentheses: in `a + (b)` the end of E is after the `)`.

> NOTE: The grammar of the each block continues with `_ "as" __ @Pattern` (optionally), so the match of steps 3 and 5 ends where `as` (possibly after white space) begins, and in step 6 the remainder `, i` of a sequence expression is left for the index clause.

> NOTE: Steps 2.c and 5.b look at the text only, so they also stop at an `as` in a comment. A comment cannot follow the `as` of an each block, so `{#each list as /* as */ T}` is rejected with `expected_pattern` for both positions; only a line comment that ends with `as`, followed by the pattern on the next line, is accepted in this way.

- [[req:notation.external.each-expression.no-as]] Without an `as` clause, a trailing `, name` is not part of the collection expression: `{#each items, i}` has the collection `items` and the index `i`.
- [[req:notation.external.each-expression.no-as-parentheses]] Without an `as` clause, the match ends before a `)` that closes parentheses around the whole collection expression, so the each block MUST be rejected with `expected_token`: `{#each (items)}`, `{#each (items), i}` and, when [TS] is true, `{#each (list as T[])}`. With an `as` clause (`{#each (items) as item}`), and for parentheses around a part of the expression (`{#each (a).concat(b)}`), the parentheses are accepted.
- [[req:notation.external.each-expression.ts-as]] When [TS] is true, the last top-level TypeScript `as` of the collection is the `as` of the each block: in `{#each list as T[] as item}` the collection is `list as T[]` and the context is `item`.
- [[req:notation.external.each-expression.hidden-suffix]] When the text from position *i* does not parse as an expression, the text from the last `as` before the failure on is hidden and parsing is retried: with [TS] true, `items as { a = 1 }` is not an expression (`{ a = 1 }` is not a type), so in `{#each items as { a = 1 }}` the collection is `items` and the context is the pattern `{ a = 1 }`.

## External nonterminal @Pattern {#sec-external-pattern}

`@Pattern` is a binding pattern: the context of an each block, the `then` value and `catch` error of an await block, and the like.

### ExternalPattern ( S, i ) {#sec-externalpattern}

```algorithm
ExternalPattern(S, i)
1. If IdentifierStart IdentifierPart* ([[ref:sec-identifier]]) matches at i, then
   a. Let e be the end of that match.
   b. If the matched name is a template reserved word, fail with the syntax error code `unexpected_reserved_word`.
   c. Go to step 4.
2. If S[i] is neither "{" nor "[", fail with the syntax error code `expected_pattern`.
3. Parse an ECMAScript BindingPattern at i in S with the ECMAScript parser (the TypeScript parser if [TS] is true). If this succeeds, let e be the end of the pattern. Otherwise,
   a. Perform bracket matching ([[ref:sec-bracket-matching]]) from i; if it fails, fail with its syntax error code.
   b. Fail with the syntax error code `js_parse_error`.
4. If [TS] is false, or the first code point after the white space following e is not ":", match S[i, e).
5. Otherwise (a type annotation), let c be the position after that ":".
   a. Let U be S[0, c - 5) followed by "_ as " followed by S[c, |S|), in which every "?" that is followed by optional white space and ":" is replaced by a space.
   b. Parse an Expression at c - 5 in U; fail if this fails. Let X be the result.
   c. If X is an assignment expression, let b be the start of its right operand; while U[b] is not "=", set b to b - 1; parse an Expression at c - 5 in U[0, b) (fail if this fails) and set X to the result.
   d. If X is a sequence expression, set X to its first operand.
   e. Match S[i, end of X).
```

- [[req:notation.external.pattern.identifier]] An identifier pattern is an `Identifier` ([[ref:sec-identifier]]).
- [[req:notation.external.pattern.destructuring]] An object or array destructuring pattern, including nested patterns, defaults and rest elements, MUST be accepted; a bracket inside a string literal (for example a default value `"}"`) does not end the pattern.
- [[req:notation.external.pattern.comments]] Comments inside a destructuring pattern MUST be recognized: a bracket in a comment does not end the pattern, so `{#each xs as { a /* } */ }}` is accepted.
- [[req:notation.external.pattern.error-expected]] A pattern that starts with a code point that cannot start an identifier and is not `{` or `[` is rejected with `expected_pattern`.
- [[req:notation.external.pattern.error-bracket]] A pattern whose brackets do not match is rejected with `expected_token`.
- [[req:notation.external.pattern.error-unterminated]] A pattern whose opening bracket is not closed before the end of the source text is rejected with `unexpected_eof`.
- [[req:notation.external.pattern.error-invalid]] A bracketed pattern that is not a valid binding pattern is rejected with `js_parse_error`.
- [[req:notation.external.pattern.binding]] The targets of a destructuring pattern are binding identifiers and nested patterns: a pattern with a member expression as a target, as in `{#each xs as { a: o.x }}`, MUST be rejected with `js_parse_error`, although it is a valid assignment pattern.
- [[req:notation.external.pattern.type-annotation]] When [TS] is true, a pattern MAY be followed by a type annotation `: Type`.

## External nonterminal @SnippetParameters {#sec-external-snippet-parameters}

`@SnippetParameters` is the signature of a snippet block after its name and white space ([[ref:sec-template-tags]]): optional type parameters (only when [TS] is true) and a parenthesized parameter list.

### ExternalSnippetParameters ( S, i ) {#sec-externalsnippetparameters}

```algorithm
ExternalSnippetParameters(S, i)
1. Let k be i.
2. If [TS] is true and S[k] is "<", perform bracket matching with the single pair "<>" from k (fail if it fails) and set k to the position after the closing ">".
3. Skip white space from k. If S[k] is not "(", fail with the syntax error code `expected_token`. Set k to k + 1.
4. If step 2 found no "<", or the text from i through the closing ">" is a TypeScript type parameter list, parse ECMAScript FormalParameters at k in S with the ECMAScript parser (the TypeScript parser if [TS] is true), as the parameters of an arrow function. If this succeeds and the next token is ")", match S[i, end of that token).
5. Let depth be 1. While k < |S| and not (S[k] is ")" and depth = 1): if S[k] is "(", set depth to depth + 1; if S[k] is ")", set depth to depth - 1; set k to k + 1.
6. If k = |S|, fail with the syntax error code `expected_token`. Otherwise fail with the syntax error code `js_parse_error`.
```

- [[req:notation.external.snippet-parameters.arrow]] The parameter list is validated as the parameter list of an arrow function: default values and destructuring MUST be accepted.
- [[req:notation.external.snippet-parameters.no-strings]] A parenthesis inside a string, template or regular expression literal or a comment in the parameter list MUST NOT be counted: `{#snippet f(a = ")")}` and `{#snippet f(a = "(")}` are accepted.

> NOTE: This concerns lists that the ECMAScript parser accepts (step 4). For a list that it rejects, step 5 counts every parenthesis, also those in literals, to decide the error code: `{#snippet f(a, a, b = "(")}` is rejected with `expected_token` and not with `js_parse_error`, because the count does not return to zero.

> NOTE: The reference implementation finds the end of a destructuring pattern by bracket matching that does not recognize comments, and the end of a snippet parameter list by counting parentheses without recognizing literals and comments, so it rejects these valid programs; it also accepts the pattern `{ a: o.x }`, because it parses the pattern as an assignment target. This document had transcribed that behavior. Corrected after the pinned version by sveltejs/svelte#19686 (commit a3bf48c1c), which lets the ECMAScript parser read patterns and parameters ([[ref:sec-annex-f-pattern-comments]]). With [TS] true it also rejects a context pattern of an each block that has a comment before a default value ([[ref:sec-annex-f-each-ts-comment]]), and throws an internal error for a type in place of the type parameters of a snippet ([[ref:sec-annex-f-snippet-type-assertion]]).

- [[req:notation.external.snippet-parameters.type-parameters]] When [TS] is true, type parameters MAY precede the parameter list (`{#snippet f<T>(a: T)}`); a `>` preceded by `=` (as in `() => void`) does not close them. The text between the brackets MUST be a TypeScript type parameter list: `{#snippet f<T U>(a: T)}` is rejected with `js_parse_error`.
- [[req:notation.external.snippet-parameters.no-ts-type-parameters]] When [TS] is false, `<` after the snippet name is not accepted: step 3 fails with `expected_token`, which is the code of the rejection unless the rule of [[ref:notation.syntax-error.ts-retry]] changes it to `js_parse_error`. For example `{#snippet f<T>(a)}` is rejected with `expected_token`, and `{#snippet f<T>(a: T)}`, whose parameters contain a type annotation, with `js_parse_error`.

## External nonterminal @LexicalDeclaration {#sec-external-lexical-declaration}

`@LexicalDeclaration` is the `let` or `const` declaration of a declaration tag ([[ref:sec-template-tags]]).

### ExternalLexicalDeclaration ( S, i ) {#sec-externallexicaldeclaration}

```algorithm
ExternalLexicalDeclaration(S, i)
1. If the text at i is "var", "interface" or "enum", followed by a code point that is not an *IdentifierPart* or by the end of S, fail (an early error of the declaration tag applies, [[ref:decl.invalid-type]]).
2. If the text at i is not "let", "const" or "type", each followed by a code point that is not an *IdentifierPart* or by the end of S, fail.
3. Parse an ECMAScript StatementListItem at i with the ECMAScript parser. If this fails at position |S| (the parser reaches the end of the source text), fail with the syntax error code `unexpected_eof`. Otherwise, if this fails, fail with the syntax error code `js_parse_error`.
4. If the statement is not a lexical or variable declaration whose kind is let or const (for example an expression statement such as `type = 1`, or a TypeScript type alias), fail.
5. Match up to the end of the statement, including a ";" if present. Automatic semicolon insertion applies before "}".
```

- [[req:notation.external.lexical-declaration.match]] `{let x = 1}`, `{const y = 2}`, a declaration with several declarators, and a declaration terminated by `;` or by a line terminator before `}` MUST be accepted as declaration tags.
- [[req:notation.external.lexical-declaration.eof]] A declaration that is incomplete at the end of the source text MUST be rejected with `unexpected_eof`: `{let x = ` as the whole source text.
- [[req:notation.external.lexical-declaration.error]] A declaration that the ECMAScript parser rejects before the end of the source text MUST be rejected with `js_parse_error`: `{let x = )}`.

> NOTE: Steps 1 and 2 look for a whole word, as [[ref:decl.invalid-type]] does. The reference implementation uses `\b` of an ECMAScript regular expression instead, which also ends the word before `$`, a non-ASCII letter or another code point that is an *IdentifierPart* but not `[A-Za-z0-9_]` ([[ref:sec-annex-f-decl-keyword]]).

> NOTE: Without a `;`, the statement ends with its last token, so a comment between that token and `}` is not part of the match and the tag is rejected with `expected_token`: `{let a = 1 /* b */}`. This differs from the comments after the expression of an expression tag ([[ref:notation.external.expression.comments]]). In `{let a = 1 /* b */;}` the comment is inside the statement.

> NOTE: `{let x = 1` at the end of the source text is a complete declaration (by automatic semicolon insertion); the declaration tag then lacks its `}`, which is `expected_token`.

- [[req:notation.external.lexical-declaration.type-expression]] When step 4 fails because the statement is an expression statement, the tag is not a declaration tag: `{type = 1}` is an expression tag assigning to `type`.

## External nonterminal @Program {#sec-external-program}

`@Program` is the content of the top-level `script` element ([[ref:sec-source-text]]).

### ExternalProgram ( S, i ) {#sec-externalprogram}

```algorithm
ExternalProgram(S, i)
1. Let k be the start of the first match at or after i of the regular expression /<\/script\s*>/. If there is none, fail.
2. Parse S[i, k) as an ECMAScript Module (TypeScript-extended when [TS] is true) with the ECMAScript parser, except that the early error for an `export { x }` that names a binding not declared in the module does not apply, and that S[i, k) is not the start of the parsed text, so that a *HashbangComment* is not permitted at its beginning. If parsing fails, fail with `js_parse_error`.
3. Match S[i, k).
```

- [[req:notation.external.program.end-tag]] The script content ends at the first `</script` followed by optional white space (including line terminators) and `>`, even inside a string or template literal or a comment. Inside a string or template literal or a block comment, the content then fails to parse (`js_parse_error`); after `//` in a single-line comment, the content before the end tag can be complete, so `<script>let a = 1; // </script>` is accepted.
- [[req:notation.external.program.no-hashbang]] A hashbang comment (`#!`) at the start of the content of an instance or module script MUST be rejected with `js_parse_error`.
- [[req:notation.external.program.undeclared-export]] `export { x }` where `x` is not declared in the script MUST NOT be rejected by the ECMAScript parser (other clauses give it meaning).

## External nonterminal @StyleSheet {#sec-external-style-sheet}

`@StyleSheet` is the content of the top-level `style` element ([[ref:sec-styling]]).

### ExternalStyleSheet ( S, i ) {#sec-externalstylesheet}

```algorithm
ExternalStyleSheet(S, i)
1. For each occurrence position k of "</style" at or after i, in order,
   a. If `Css` ([[ref:sec-style-sheet-syntax]]) matched in S at i ends at k, match S[i, k).
2. Fail.
```

- [[req:notation.external.style-sheet.first-complete]] The style sheet ends at the first occurrence of `</style` at which `Css` ([[ref:sec-style-sheet-syntax]]), matched in S from i, ends. This is the case whenever the content before the occurrence is a complete style sheet and no earlier occurrence ends it. An occurrence that `Css` reads as part of a comment, a string or a block does not end it: in `<style>/* </style> */ p {}</style>`, the content is `/* </style> */ p {}`.

> NOTE: The content is not always a complete style sheet as a text of its own. The lookahead `&CssValue` of `CssBlockItem` can read past the end tag, so in `<style>i{color/*b: red;}</style>*/;` the style sheet ends at `</style`, although the content before it, read alone, has a comment that is not closed ([[ref:sec-style-sheet-syntax]]).

> NOTE: This is equivalent to the reference reading CSS rules until it finds `</style` between two top-level rules.

## External nonterminals @UnicodeIDStart, @UnicodeIDContinue and @UnicodeUppercaseLetter {#sec-external-unicode}

Each matches exactly one code point: one with the Unicode property `ID_Start` (as used by the ECMA-262 production *UnicodeIDStart*), `ID_Continue` (*UnicodeIDContinue*), or General Category `Lu` (uppercase letter), respectively, and fails otherwise. The version of Unicode is implementation-defined (Annex E).

These externals are tested through [[ref:sec-identifier]] and the component-name rules of [[ref:sec-markup]].
