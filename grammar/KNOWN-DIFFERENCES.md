# Known differences between the PEG and the reference parser

The notation is a PEG plus external nonterminals and captures/back-references
(`$name:e`, `$=name`; CONTRIBUTING.md section 5). The reference parser is
a hand-written, stack-based recursive-descent parser. Some of its behavior is
context-sensitive and cannot be written as a PEG production. This file lists
those places, says how the specification is expected to handle each one, and
says what the differential test (`grammar/differential.js`) does about it.

What the differential test compares:

- **acceptance**: the grammar matches the whole preprocessed source from
  `Component` if and only if the reference `parse(source, { modern: true })`
  succeeds. There are two exceptions, both explicit allow lists:
  - a rejection whose error code is listed in `early-error-codes.json`. Such a
    code is an early error of the spec (static semantics), so the grammar is
    allowed to accept the text. Each entry cites the clause that defines the
    early error, and `check.js` fails if that clause id does not exist;
  - a corpus file listed in `reference-defects.json`, on which the reference is
    defective (KD-14). Each entry cites the clause that specifies the intended
    behavior. An entry whose file no longer mismatches is reported as stale and
    fails the check.
- **top-level structure** (when both accept): the kinds and `[start, end)` spans
  (UTF-16 offsets) of the reference's top-level nodes (`fragment.nodes`, plus
  `instance`, `module`, `css` and `options`) must equal the outermost parse-tree
  nodes whose nonterminal is listed in `node-map.js`.
- **template tree** (when both accept and the top level agrees): every node of
  every nested fragment of the reference AST (element content, block branches,
  snippet bodies; not attribute values), in source order, with its kind, span
  and nesting depth, must equal the parse-tree nodes listed in `node-map.js`, in
  source order, with their span and the number of enclosing listed nodes. A
  listed node with the same span as the closest enclosing listed node counts as
  the same node (`SpecialElement` around `SvelteHead`). An `{:else if}` is
  compared by its start only: the reference gives it the end of the whole
  block, the grammar (`IfBlockElseIf`) the end of its branch. The content of
  nested `script`, `style` and `textarea` elements is not compared (KD-13).

It does **not** compare error codes, error positions, attributes, or the
contents of expressions. Those belong to the conformance suite and to
`test-externals.js`.

The corpus is the reference test samples, the conformance suite
(`tests/suite/`), and the hand-written edge cases in `grammar/corpus/` (implicit
closing, end tag matching, raw text, block branches).

## Current numbers

Run on 2026-12-22 against svelte@5.59.2 (`node grammar/check.js`), with the
samples of svelte 5.61.1 (`../svelte`). The corpus grows with the conformance
suite, so the totals change; the allowed rows are what each deviation below
accounts for.

| result | files |
|---|---|
| corpus | 23754 |
| both accept, same top level and same template tree | 22725 |
| both reject | 620 |
| allowed: reference early error, grammar accepts (`early-error-codes.json`) | 388 |
| allowed: reference defect (`reference-defects.json`, KD-14) | 21 |
| mismatches | 0 |

Allowed early errors by code: `attribute_duplicate` 50,
`svelte_options_invalid_attribute_value` 43, `directive_invalid_value` 33,
`svelte_meta_invalid_placement` 29, `tag_invalid_name` 25,
`svelte_options_invalid_tagname` 21, `directive_missing_name` 20,
`svelte_options_invalid_customelement_props` 20,
`svelte_options_reserved_tagname` 15, `svelte_options_invalid_customelement` 14,
`svelte_meta_duplicate` 11, `debug_tag_invalid_arguments` 9,
`svelte_element_missing_this` 9, `script_invalid_context` 9,
`script_reserved_attribute` 9, `render_tag_invalid_expression` 9,
`svelte_meta_invalid_tag` 7, `script_duplicate` 7,
`svelte_options_invalid_attribute` 7, `svelte_options_unknown_attribute` 6,
`script_invalid_attribute_value` 5, `declaration_tag_invalid_type` 5,
`svelte_meta_invalid_content` 4, `svelte_options_invalid_customelement_shadow`
4, `svelte_component_invalid_this` 4, `const_tag_invalid_expression` 3,
`style_duplicate` 3, `svelte_options_deprecated_tag` 2,
`svelte_component_missing_this` 2, `element_invalid_closing_tag` 2 (KD-4),
`element_invalid_closing_tag_autoclosed` 1 (KD-4).

Each of these is a static semantic rule over an otherwise well-formed text: a
uniqueness or placement rule (KD-6), a validation of a name, an attribute value
or a parsed expression, or the context-dependent classification of KD-4. The
clause that states each one is in `early-error-codes.json`.

## KD-1 End tag names must match the start tag

`<div></span>` is rejected by the reference (`element_invalid_closing_tag`). A
plain PEG cannot check that two names are equal; the capture/back-reference
extension can. **Spec:** capture the start tag name and match the end tag with a
back-reference, as the mini fixture does
(`fixtures/mini/spec/02-markup/02-elements.md`):

```
RegularElement ::= ... / "<" $tag:ElementName RegularElementAttributes ("/>" / ">" Fragment EndTag)
EndTag ::= "</" $=tag _ ">"
```

`EndTag` sees the `tag` captured by the innermost enclosing `RegularElement`
invocation (dynamic scope), and the comparison is exact (case-sensitive), as in
the reference. With this, `<div></span>` is rejected by the grammar and the
differential test counts it as "both reject". On the mini fixture this removed
the `early-error element_invalid_closing_tag` row (1 file, now a match).

The spec (`spec/02-markup/05-elements.md`) does this: every element production
captures `tag`, and `EndTag ::= "</" $=tag _ ">"`. `element_invalid_closing_tag`
and `element_invalid_closing_tag_autoclosed` stay in `early-error-codes.json`
only for the `title` and `slot` cases of KD-4; every other end tag that names no
open element is rejected by the grammar.

## KD-2 Implicitly closed elements

The reference closes open elements implicitly, following the HTML rules for
omitted end tags (`closing_tag_omitted`). Both cases below are accepted:

- `<ul><li>a<li>b</ul>`: a start tag closes an open `li`/`p`/`option`/...
- `<div><p>a</div>`: an end tag closes every open element above the one it
  names, and emits the warning `element_implicitly_closed`.

**Spec:** both cases are expressed in the grammar of
`spec/02-markup/05-elements.md`, and the markup chapter also states them as
"Supplemental syntax" with the stack algorithm (`HandleStartTag`,
`HandleEndTag`) in `spec/02-markup/06-html-structure.md`. There is no
remaining deviation:

- **closed by a start tag.** Each closable element has a content production
  that stops in front of a start tag that closes it (`RegularElementClosedByLi`
  and so on, the table of the HTML optional end tag rules). The reference
  checks only the innermost open node, and pops only once: in `<tr><td>a<tr>`,
  the second `tr` closes the `td` and then becomes a child of the first `tr`,
  even though `tr` also closes `tr`. The content productions express this with
  `RegularElementOmittedEnd`, which matches a closable element that ends in
  front of a closing start tag: the closer check is made only for a node that
  does not immediately follow such a chain
  (`(!RegularElementClosedByTr RegularElementOmittedEnd* Node)*`). Before this,
  the grammar closed both elements; the top level was the same, so only the
  template-tree comparison and the `implicit-close-*-chain*` files of
  `grammar/corpus/` show it.
- **closed by an end tag.** Every regular element (other than raw text
  elements and `textarea`) may also end, without consuming anything, in front
  of an end tag that does not name it: `RegularElementMismatchedEnd ::=
  &("</" !($=tag ElementNameEnd))`. The enclosing nodes then try the end tag
  in turn. Components, special elements and blocks have no such alternative,
  so an end tag cannot close an element across them, and an end tag that names
  no open element is not consumed by anything and the match fails, like the
  reference's `element_invalid_closing_tag`.

## KD-3 Raw text elements

Nested `script` and `style` elements (not at the top level) contain raw text
up to the first `</script>` / `</style>`, matched exactly and
case-sensitively. A `textarea` contains text and expression tags up to the
first match of `</textarea(\s[^>]*)?>`, matched ASCII case-insensitively.
`title` inside `svelte:head` is an ordinary element. All of these can be
written as dedicated productions placed before `RegularElement`, using `i"..."`
for the case-insensitive textarea end tag. This is not a deviation, just a
reminder for the markup chapter.

## KD-4 Context-dependent node classification

The reference parses `title` inside `svelte:head` as `TitleElement`, and
`slot` outside a declarative shadow root (`template[shadowrootmode]`) as
`SlotElement`. The syntax is that of a regular element. **Differential:** the
grammar nonterminal `RegularElement` may match the reference kinds
`RegularElement`, `TitleElement` and `SlotElement` (see `node-map.js`).

One consequence on acceptance: the reference closes only nodes of type
`RegularElement` implicitly at an end tag (KD-2), so an end tag that would
close a `TitleElement` or a `SlotElement` implicitly is rejected
(`element_invalid_closing_tag`, or `element_invalid_closing_tag_autoclosed`
when the end tag names the element most recently closed by a start tag). The
grammar matches these elements with `RegularElement` and accepts. Whether a
`slot` is a slot element depends on an attribute of an ancestor, which the
grammar does not track, so the spec states the rule in `HandleEndTag` and
`ClassifyElement` (`spec/02-markup/06-html-structure.md`,
`spec/02-markup/05-elements.md`) and the codes are in `early-error-codes.json`.
Count: 3 files, all in `grammar/corpus/` (`early-closing-tag-*`); no reference
sample has this shape.

## KD-5 Top-level `script` / `style`

`script` and `style` are script and style elements only as direct children of
the root, and then their start tags use the static attribute syntax. **Spec:**
`Component` lists `ScriptElement` and `StyleElement` before `Node`, and guards
`Node` with a negative lookahead so that a top-level `<script`/`<style` start
tag can never fall back to a regular element. See
`fixtures/mini/spec/01-source-text/01-component.md`. Without the guard, a
`<style>` whose content is not valid CSS is accepted as a regular element,
while the reference rejects it.

## KD-6 Placement and uniqueness rules

These are early errors in `early-error-codes.json`:

- root-only special elements (`svelte:head`, `svelte:options`,
  `svelte:window`, `svelte:document`, `svelte:body`) must be at the top level
  and occur at most once;
- at most one instance script, one module script and one style element;
- attribute names on an element must be unique.

A PEG could express some of these, but early errors are clearer.

## KD-7 Each block `as`, TypeScript assertions, sequence expressions

In TypeScript mode `{#each items as item}` would parse `items as item` as a
type assertion. The reference hides text and retries, and strips a trailing
assertion. It also reads `{#each items, i}` as a sequence expression and then
backs up. All of this is inside `@EachBlockExpression` (see EXTERNALS.md), so
there is no deviation.

## KD-8 Style sheet boundary

`StyleElement` uses the style sheet grammar of the styling chapter directly:
`">" Css "</style"`. `Css` cannot begin a top-level item with `<`, and a
`</style` inside a comment, a string or a block is part of the style sheet, so
`Css` stops at the first `</style` between two top-level rules, which is where
the reference stops. The external `@StyleSheet` (defined in 00-front and still
checked by `test-externals.js`) ends at the first `</style` before which the
text is a complete style sheet; the two agree because no `Css` production looks
past the end of a complete top-level rule. The differential test agrees on
every corpus file with a top-level `style` element. The corpus files where
only the reference fails while reading CSS are reference defects (KD-14).

## KD-9 Unicode tables

`@UnicodeIDStart` and `@UnicodeIDContinue` use acorn's identifier tables, which
are what the reference uses for identifiers. The reference classifies
component names with the JavaScript engine's `\p{...}` regular expression
tables, and `@UnicodeUppercaseLetter` uses those too. The two Unicode versions
can differ for newly assigned code points. This is implementation-defined
(Annex E).

## KD-10 Loose mode and error recovery

`parse(source, { loose: true })` and all of the reference's error recovery
are out of scope.

## KD-11 Error codes

For text that both the grammar and the reference reject, the differential test
does not compare error codes. The spec gives each syntax error a code (Annex
C), and `compile-error` conformance tests check those codes.

## KD-12 Recursion depth

The interpreter is recursive. Markup nested thousands of levels deep can
exceed the JavaScript stack and is reported as `grammar-exception`. No corpus
file comes close.

## KD-13 Content of raw text elements and `textarea`

The grammar matches the content of a nested `script` or `style` element as
raw text and the content of a `textarea` as text and `AttributeValueExpression`
(KD-3); it produces no `Text` or `ExpressionTag` nodes there. The reference
AST has such nodes in the element's fragment. Acceptance and the element's own
span are compared; the template-tree comparison does not descend into these
three elements. This is a difference of tree shape only, not of the accepted
language.

## KD-14 Reference defects

`reference-defects.json` lists corpus files on which the reference parser (the
pinned version) is defective. Each entry gives the clause that specifies the
intended behavior and the reason. The conformance tests among them are expected
failures of the reference. The defects are, with their entry in Annex F:

- a CSS escape above U+10FFFF (`\110000`) throws a `RangeError` without an error
  code (`sec-annex-f-css-escape`); the grammar accepts it;
- comments in destructuring patterns, and literals and comments in snippet
  parameters, are not recognized when the end is searched, and a member
  expression is accepted as the target of a pattern
  (`sec-annex-f-pattern-comments`); `@Pattern` and `@SnippetParameters` follow
  the clauses instead (EXTERNALS.md);
- An+B expressions with a negative coefficient or integer or an upper-case `N`
  are rejected (`sec-annex-f-css-nth-sign`);
- `url(` is recognized only in lower case (`sec-annex-f-css-url-case`).

The last three were fixed in later versions of svelte. When the corpus comes from
a checkout of a later version (`../svelte` on its main branch), it contains the
samples that those fixes added. The two on which the pinned reference and the
grammar differ (`css/samples/nth-child-signed-an-plus-b` and
`css/samples/url-case-insensitive`) are listed with their `../svelte/` path.
With a checkout of the pinned version, as in CI, they are not in the corpus and
the entries have no effect.
