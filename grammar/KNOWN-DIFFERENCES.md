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
  succeeds. The one exception is a rejection whose error code is listed in
  `early-error-codes.json`. Such a code is an early error of the spec (static
  semantics), so the grammar is allowed to accept the text.
- **top-level structure** (when both accept): the kinds and `[start, end)` spans
  (UTF-16 offsets) of the reference's top-level nodes (`fragment.nodes`, plus
  `instance`, `module`, `css` and `options`) must equal the outermost parse-tree
  nodes whose nonterminal is listed in `node-map.js`.

It does **not** compare error codes, error positions, or anything below the
top level. Those belong to the conformance suite and to `test-externals.js`.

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

`element_invalid_closing_tag` and `element_invalid_closing_tag_autoclosed` are
still listed in `early-error-codes.json`, so a spec that keeps an any-name
`EndTag` plus an early error remains valid. The `_autoclosed` case
(`<p><pre></pre></p>`: `<pre>` implicitly closes the `p`, so `</p>` has nothing
to close) depends on KD-2, not on name equality. It stays "allowed" for the
mini fixture, which does not model implicit closing.

## KD-2 Implicitly closed elements

The reference closes open elements implicitly, following the HTML rules for
omitted end tags (`closing_tag_omitted`). Both cases below are accepted:

- `<ul><li>a<li>b</ul>`: a start tag closes an open `li`/`p`/`option`/...
- `<div><p>a</div>`: an end tag closes every open element above the one it
  names, and emits the warning `element_implicitly_closed`.

Which element gets closed depends on the stack of open elements, and in the
second case on the end tag's name. A PEG can express the first case. Give each
element with an omissible end tag a production that may end in front of the
start tags that close it. The second case needs the name of an ancestor, so
it is context-sensitive. **Spec:** handle it in a "Supplemental syntax"
paragraph of the markup chapter (a tree-construction step, like HTML's), or
with the capture extension. Until then the differential test reports such
files as `false-reject @ ... near "</element"` (with the KD-1 back-reference in
place, the failure is reported at the end tag, `expected $=tag "li"`, rather
than at the end of input). They are real mismatches; nothing allows them.

A `$=tag` only sees the innermost `tag`, so the ancestor names are not
directly visible. A possible encoding (a sketch, not implemented or tested in
the mini fixture): let an element end without consuming anything in front of
an end tag that does not name it, `&("</" !($=tag _ ">"))`, and let the
ancestors check the name in turn. If no ancestor matches, the outermost
`Fragment` cannot consume the end tag and the whole match fails, like the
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

## KD-8 `@StyleSheet` boundary

`@StyleSheet` ends at the first `</style` before which the text is a complete
style sheet. The reference ends at the first `</style` that it reaches between
two top-level rules. The two agree whenever the CSS reader does not look past
the end of a complete rule. No corpus file is known where they disagree. One
theoretical case is a statement at-rule without a semicolon right before
`</style`.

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
