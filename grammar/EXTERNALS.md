# External nonterminals

This file defines every external nonterminal (`@Name`) the grammar may use, the
parse parameter they depend on, and the source text preprocessing that happens
before the goal symbol `Component` is matched. It is written so that the
notational conventions clause (`spec/00-front`) and the source text clause
(`spec/01-source-text`) can adopt it nearly verbatim. Each definition is
implemented in `grammar/externals.js` and is checked against the reference
parser by `node grammar/test-externals.js` (every read site in the reference
corpus, plus hand-written negative cases), except on the files of
`reference-defects.json`, where the reference does not conform.

An external nonterminal not listed here is an error (`unknown-external`). To
add one, implement it in `externals.js`, document it here, and add self-test
cases.

## General conventions

- An external nonterminal is a function of the source text *S*, a position *i*
  in *S*, and the parse parameter [TS]. It either **fails** or **matches**
  *S*[*i*, *e*) for exactly one end position *e* ≥ *i*. It never backtracks to a
  different *e*: like every PEG expression it is deterministic and possessive.
- Positions are code point offsets in the grammar; the implementation works on
  UTF-16 offsets internally. No external ends inside a surrogate pair.
- **The ECMAScript parser** means a parser for the ECMAScript 2025 syntactic
  grammar (ECMA-262, 16th edition) with the *Module* goal symbol (so all code
  is strict mode code and `await` is permitted at the top level), which also
  detects the ECMA-262 early errors that are local to the parsed text. When
  [TS] is true it additionally accepts TypeScript syntax (type annotations,
  type assertions, generics, `satisfies`, non-null assertions, type-only
  declarations, ...). The reference parser is acorn 8.19.0
  (`ecmaVersion: 16`, `sourceType: 'module'`) with
  `@sveltejs/acorn-typescript` 1.0.13; the exact TypeScript syntax accepted is
  implementation-defined (Annex E) beyond what conformance tests exercise.
- **Parsing an Expression at *i*** means: skip white space, line terminators
  and comments starting at *i*; then parse an ECMAScript `Expression[+In, ~Yield, +Await]`
  deterministically with one token of lookahead (cover grammars are refined as
  in ECMA-262), stopping before the first token that cannot continue the
  expression. This **fails** if no complete expression can be parsed, if an
  early error is detected in the expression, or if the token immediately
  following the expression cannot be tokenized (for example an invalid code
  point such as `@`, or an unterminated string, template or comment). Its
  **result** is the expression, with parentheses retained, and its **end** is
  the larger of the end of the expression and the end of the last comment that
  occurs between the expression and the following token.

> NOTE: The token following an expression is examined but not consumed.
> Therefore `{x @}` is not well formed even though `x` is a complete
> expression: `@` is not an ECMAScript token.

## Parse parameter [TS]

The parse parameter [TS] is true if and only if the source text (after removal
of a leading U+FEFF, before trimming) contains, outside HTML comments, a
`script` start tag with a `lang` attribute whose value is `ts`. Precisely: let
*R* be the regular expression

```
/<!--[^]*?-->|<script\s+(?:[^>]*|(?:[^=>'"/]+=(?:"[^"]*"|'[^']*'|[^>\s]+)\s+)*)lang=(["'])?([^"' >]+)\1[^>]*>/g
```

and let *m* be the first match of *R* in the text whose second character is
`s`. [TS] is true iff *m* exists and its third capture group is `ts`. This is a
property of the raw text: the match need not be the start tag of the top-level
script element.

## Source text preprocessing

Before `Component` is matched:

1. If the source text starts with U+FEFF, that code point is removed.
2. All trailing code points that are ECMAScript *WhiteSpace* or
   *LineTerminator* code points are removed (as `String.prototype.trimEnd`).

All positions (and therefore spans of AST nodes) are relative to the text after
step 1.

## Definitions

### @Expression

Matches the text consumed by parsing an Expression at *i* (see General
conventions); fails if that fails.

Used for: expression tags `{...}` in fragments and attribute values, the
expressions of `{#if}`, `{:else if}`, `{#key}`, `{#await}`, `{@html}`,
`{@render}`, `{@debug}`, `{@const}` (initializer), `{@attach}`, spread
attributes `{...}`, and the key of an each block.

> NOTE: The reference has a fast path for an identifier or a `a.b.c` member
> chain followed by optional white space and `}`; it is observably equivalent
> to the general rule.

### @EachBlockExpression

The collection expression of an each block, read so that a following `as`
clause is not consumed by a TypeScript `as` assertion and so that
`{#each items, i}` (no `as`) works. Let *S* be the source text and *i* the
position (immediately after the white space that follows `#each`).

1. Let *T* be *S*.
2. Repeat:
   1. Parse an Expression at *i* in *T*. If this succeeds, let *E* be the
      expression and *end* its end, and exit the loop.
   2. Otherwise, let *p* be the position at which parsing failed, and let
      *k* be *p* − 2. While *k* > *i* and *T*[*k*, *k*+2) is not `as`, decrease
      *k* by 1. If *k* ≤ *i*, **fail**. Set *T* to the prefix of *S* of length
      *k* (the text from *k* on is hidden) and repeat.
3. Let *j* be the position after skipping white space from *end* in *S*. If
   *S*[*j*, *j*+2) is `as`, **match** *S*[*i*, *j*).
4. Remove the parentheses around *E*, if any. If *E* is a sequence expression,
   let *E* be its first operand and remove the parentheses around it, if any.
   The end of *E* is then before a `)` that was removed.
5. Find, in pre-order, the outermost TypeScript `as` expression *A* within *E*
   whose end equals the end of *E*. If there is one: let
   *k* be the start of *A*'s type annotation minus 2; while *S*[*k*, *k*+2) is
   not `as`, decrease *k* by 1; **match** *S*[*i*, *k*).
6. Otherwise **match** *S*[*i*, end of *E*).

> NOTE: The grammar continues with `_ "as" __ @Pattern` (optional), so the
> match of step 3 and step 5 ends where `as` (possibly after white space)
> begins, and in step 6 the remainder `, i` of a sequence expression is left
> for the index clause.

### @Pattern

A binding pattern as used for the context of an each block, the `then` value
and `catch` error of an await block, and the declared pattern of `{@const}`.

1. If an *IdentifierName* starts at *i* (code points as in `@UnicodeIDStart` /
   `@UnicodeIDContinue` plus `$`, `_`, ZWNJ, ZWJ; escapes are not recognized),
   let *e* be its end. If the name is one of the reserved words listed under
   `Identifier` below, **fail**. Otherwise go to step 4.
2. If *S*[*i*] is neither `{` nor `[`, **fail**.
3. Parse an ECMAScript *BindingPattern* at *i* in *S* with the ECMAScript parser.
   If this succeeds, let *e* be the end of the pattern. Otherwise **fail**, with
   the syntax error code of **bracket matching** (below) from *i* if bracket
   matching fails, and `js_parse_error` if it does not. A target that is a member
   expression (`{ a: o.x }`) or is parenthesized is valid only in an assignment
   pattern, so the parse fails. The token after the pattern is not examined.
4. If [TS] is false, or the first code point after white space following *e* is
   not `:`, **match** *S*[*i*, *e*).
5. Otherwise (a type annotation), let *c* be the position after that `:`. Form
   the text *U* = *S*[0, *c*−5) + `_ as ` + *S*[*c*, end) in which every `?`
   followed by optional white space and `:` is replaced by a space. Parse an
   Expression at *c*−5 in *U*; fail if this fails. If the result is an
   assignment expression, let *b* be the start of its right operand, decrease
   *b* until *U*[*b*] is `=`, and instead parse an Expression at *c*−5 in
   *U*[0, *b*) (fail if this fails). If the result is a sequence expression,
   take its first operand. **Match** *S*[*i*, end of that result).

**Bracket matching** from an opening bracket at *i*, with bracket pairs `{}`,
`()` and `[]`: scan forward keeping a stack of open brackets; skip string
literals delimited by `'`, `"` or `` ` `` (a backslash escapes the next code
point; inside a template, `${` starts a nested bracket match); a closing
bracket that does not match the top of the stack fails; the match ends after
the closing bracket that empties the stack; reaching the end of the text fails.
Comments and regular expression literals are *not* recognized. With the single
pair `<>` (used by `@SnippetParameters`), a `>` immediately preceded by `=` is
not a bracket. With the default pairs, bracket matching never decides whether a
pattern is accepted or where it ends; it only chooses the code of a pattern that
the ECMAScript parser rejects.

> NOTE: The reference (svelte 5.59.2) finds the end of the pattern by bracket
> matching and parses the text up to there as an assignment target. It therefore
> rejects a pattern with a bracket or a quote in a comment and accepts a member
> expression as a target. This is a defect (Annex F,
> `sec-annex-f-pattern-comments`), fixed after the pinned version by
> sveltejs/svelte#19686.

### @SnippetParameters

The signature of a snippet block after its name (and white space): optional
type parameters (only when [TS]) and a parenthesized parameter list.

1. Let *k* be *i*. If [TS] is true and *S*[*k*] is `<`, set *k* to the result
   of bracket matching with the pair `<>` from *k* (fail if it fails). The text
   up to there must be TypeScript type parameters, otherwise **fail** (after
   steps 2 and 4 have had the chance to give the code `expected_token`).
2. Skip white space from *k*. If *S*[*k*] is not `(`, **fail**. Increase *k* by 1.
3. Parse ECMAScript *FormalParameters* at *k* in *S* with the ECMAScript parser,
   as the parameters of an arrow function (no duplicate names, no `await`
   expression). If this succeeds and the next token is `)`, **match** *S*[*i*, end
   of that token). The token after the `)` is not examined.
4. Otherwise **fail**. The code is `expected_token` if counting parentheses from
   *k*, without recognizing literals and comments, does not reach the `)` of the
   list before the end of *S*, and `js_parse_error` if it does.

> NOTE: The reference (svelte 5.59.2) finds the end of the list by counting
> parentheses, so it rejects lists in which a literal or a comment contains an
> unbalanced parenthesis (Annex F, `sec-annex-f-pattern-comments`), fixed after
> the pinned version by sveltejs/svelte#19686.

### @LexicalDeclaration

A `let` or `const` declaration in a declaration tag.

1. If the text at *i* is `var`, `interface` or `enum` followed by a non-word
   character (regular expression `\b`), **fail**.
2. If the text at *i* is not `let` or `const` or `type`, each followed by `\b`,
   **fail**.
3. Parse an ECMAScript *Statement* (StatementListItem, including declarations)
   at *i* with the ECMAScript parser; **fail** if this fails.
4. If the statement is not a `VariableDeclaration` (for example an expression
   statement such as `type = 1`, or a TypeScript type alias), or its kind is
   not `let` or `const`, **fail**.
5. **Match** up to the end of the statement (including a `;` if present;
   automatic semicolon insertion applies before `}`).

### @Program

The contents of the top-level `script` element.

1. Let *k* be the start of the first match at or after *i* of the regular
   expression `</script\s*>`. If there is none, **fail**.
2. Parse *S*[*i*, *k*) as an ECMAScript *Module* (TypeScript-extended when
   [TS]) with the ECMAScript parser, except that the early error for
   `export { x }` naming a binding that is not declared in the module does not
   apply. If parsing fails, **fail**.
3. **Match** *S*[*i*, *k*).

### @StyleSheet

The contents of the top-level `style` element.

1. For each occurrence position *k* of `</style` at or after *i*, in order: if
   *S*[*i*, *k*) is a well-formed style sheet as defined by the styling
   chapter (the reference: `parseCss` of `svelte/compiler` succeeds),
   **match** *S*[*i*, *k*).
2. If there is no such occurrence, **fail**.

> NOTE: This is equivalent to the reference reading CSS rules until it finds
> `</style` between two top-level rules: an occurrence of `</style` inside a
> string, comment, or block leaves an incomplete style sheet before it.

### @UnicodeIDStart, @UnicodeIDContinue, @UnicodeUppercaseLetter

Each matches exactly one code point: one with the Unicode property `ID_Start`
(as used by ECMA-262 *UnicodeIDStart*), `ID_Continue` (*UnicodeIDContinue*),
or General_Category `Lu` respectively. The Unicode version is that of the
implementation (Annex E).

## Proposed grammar for `_`, `__`, `Identifier`, `LineTerminator`

The reference parser's notion of white space (`allow_whitespace`,
`require_whitespace`, and `\s` in its regular expressions) is the set of
ECMAScript *WhiteSpace* and *LineTerminator* code points. This is wider than
the `[ \t\n\r\f]` given in CONTRIBUTING.md section 5: U+000B, U+00A0, U+1680,
U+2000–U+200A, U+2028, U+2029, U+202F, U+205F, U+3000 and U+FEFF are white
space too (for example `{#if x}` is accepted by the reference). The
proposal follows the reference:

```grammar
_ ::= [\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}]*
__ ::= [\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}]+
```

`Identifier` is what the reference's `read_identifier` accepts: an ECMAScript
*IdentifierName* without escape sequences that is not one of the reserved
words below. The list is the reference's (it includes `arguments`, `eval` and
the strict mode reserved words, and excludes `as`, `of`, `async`, `get`, ...).
`"in"` must come after `"instanceof"` and `"interface"` because PEG choice is
ordered and the boundary check follows the choice:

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

`LineTerminator` (ECMA-262 *LineTerminator*):

```grammar
LineTerminator ::= [\n\r\u{2028}\u{2029}]
```

Only define `LineTerminator` in a normative block if some production uses it:
`check.js` reports nonterminals unreachable from `Component` as errors. If it
is only needed in prose, mark its block `<!-- grammar: informative -->`.

Component names (`<Foo>`, `<foo.bar>`) are classified by the reference with
the regular expression
`^(?:\p{Lu}[$‌‍\p{ID_Continue}.]*|\p{ID_Start}[$‌‍\p{ID_Continue}]*(?:\.[$‌‍\p{ID_Continue}]+)+)$`
applied to the whole tag name; `@UnicodeUppercaseLetter`, `@UnicodeIDStart`
and `@UnicodeIDContinue` make this expressible in the grammar.
