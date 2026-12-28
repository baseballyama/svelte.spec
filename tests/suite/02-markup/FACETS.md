# Facet checklist: 02-markup

One section per requirement of `spec/02-markup`. Each line is a facet (positive, boundary, negative, mode, interaction, dynamic update, algorithm branch) followed by the tests that cover it, or `n/a` with the reason. Test names are directories of this folder. (EF) marks a test that is an expected failure of the reference implementation (`tests/adapters/reference.expected-failures.json`); (expected failure) marks a test that fails against the reference and is reported as a defect candidate (see the end of this file).

Mode conventions: runtime tests run in client, server and hydrate unless their description says otherwise; a test without runes syntax and without `runes` is compiled in legacy mode. Compile kinds compile only the entry, for the client, so server and hydrate are n/a for every early error and compile warning ("compile time" below). Legacy and runes mode give the same markup semantics; tests are written in either mode, and the facets that differ between modes (attr.unquoted-sequence, attr.sequence-expression, attr.warning.quoted, the svelte-ignore list syntax) have a test for each mode.

## Syntax ([[sec-fragments-syntax]])

## Static semantics: syntax error codes ([[sec-fragments-syntax-errors]])

### markup.error.unexpected-eof
- start tag: eof-in-start-tag
- attribute value: eof-in-attribute-value
- textarea content: textarea-eof
- after `<`: eof-after-lt
- after `<!--`: eof-after-comment-open
- server/hydrate: n/a (compile kinds compile for the client only; the check is at compile time)

### markup.error.expected-token
- `>` of a start tag: start-tag-missing-gt
- `>` of an end tag (attribute, `/`): end-tag-with-attribute, end-tag-with-slash
- `-->`: comment-unterminated, comment-short (see markup.comment.unterminated)
- `}` after an expression tag: expression-tag-unclosed, expression-tag-extra-token
- `}` after an attribute expression: attr-expression-extra-token
- `}` after a shorthand identifier: attr-shorthand-unclosed, attr-shorthand-not-identifier
- `}` after a spread expression: attr-spread-unclosed
- end tag of a nested script/style: raw-text-unterminated, raw-text-end-tag-space
- `=` before a quoted value: attr-quote-without-equals, attr-quote-after-space
- server/hydrate: n/a (compile kinds compile for the client only; the check is at compile time)

### markup.error.expression-runs-on
- in text: expression-runs-on-markup
- in an attribute value: expression-runs-on-attribute
- near miss (prefix parses, then a stray token): expression-tag-extra-token (expected_token)

### markup.error.element-unclosed
- regular element innermost: element-unclosed, void-case-sensitive
- closable element: element-unclosed-closable
- block innermost inside an element: element-unclosed-inner-block (block_unclosed)
- component innermost: element-unclosed-inner-component (block_unclosed)

### markup.error.block-close-in-element
- close tag: element-unclosed-in-block
- close tag while a closable li is open: autoclose-li-block-close
- continuation: element-continuation-in-block

## Static semantics: tree construction ([[sec-tree-construction]])

## Runtime semantics: client ([[sec-fragments-runtime]])

### markup.fragment.order
- positive (elements, text, expression tags in order): element-syntax-basic
- void element followed by nodes: void-elements-all (command: see markup.void.command, the DOM position is implementation-defined)
- dynamic: order kept when blocks insert content is owned by 09-control-flow

## Syntax ([[sec-text-syntax]])

### text.syntax.delimiters
- `>` and `}` literal: text-literal-gt-brace
- `<` followed by white space rejected: text-lt-space
- escaped forms (`&lt;`, `&#123;`): charref-named, text-literal-gt-brace

## Character references ([[sec-character-references]])

### text.charref.named
- one test per entry of the table (2231 names with and without `;`, compared with the host HTML parser; the few two-code-point references are skipped, Annex E): charref-named-table
- spot checks in text runs: charref-named
- static text with fragments: 'tree': fragments-tree-markup
- modes: client, server, hydrate in every runtime test above
- values 0, surrogates, out of range, 10 in text: n/a, implementation-defined (Annex E)

### text.charref.named-without-semicolon
- every legacy name without `;`: charref-named-table
- followed by an alphanumeric in text: charref-named-without-semicolon

### text.charref.attribute-without-semicolon
- followed by `=`, by an alphanumeric, by `_` (kept) and by `-` (decoded): charref-attribute-without-semicolon

### text.charref.decimal
- with and without `;`, in text runs and attribute values: charref-decimal

### text.charref.hex
- `x` and `X`, with and without `;`, astral code point, `&#x` without digits kept, client and server (parsed output): charref-hex
- supplementary planes 1 and 2 and the special-purpose ranges (ValidateCharacterReference steps 6 and 7, boundaries U+E0001, U+E007F, U+E0100, U+E01EF, U+2FFFF): charref-supplementary-special-plane
- values outside the ranges: n/a, implementation-defined (Annex E)

### text.charref.unknown
- unknown name, `&#` and `&#x` without digits: charref-unknown, charref-hex

### text.charref.attribute-line-feed
- `&#x0A;` and `&#10;` in attribute values: charref-line-feed-attribute

### text.charref.windows-1252
- 128, 0x99, 150 and an undefined byte (129, kept): charref-windows-1252

### text.charref.no-other-decoding
- string literal in an expression tag: charref-not-in-expression
- nested script raw text: raw-text-script-nested
- comment data (preserved) and nested style raw text: charref-not-in-comment-style

## Static semantics: warnings ([[sec-text-warnings]])

### text.warning.bidi
- text, one warning per maximal run (two runs in two text nodes; a run of two code points is one warning): bidi-text
- two runs separated by another code point in one text node: bidi-text-runs-one-node
- attribute text part: bidi-attribute
- code point at the start of a text node: bidi-text-start
- after decoding (character references in text and attribute): bidi-text-charref

### text.warning.bidi-js
- instance script string: bidi-js-string
- module script string: bidi-js-module-script
- template literal: bidi-js-template
- markup expression: bidi-js-markup-expression
- one warning per literal (EF): bidi-js-two-strings
- `\u` escape sequence in a string literal (value; no literal control character in the source): bidi-js-escaped
- `\u{...}` escape sequence in a template literal element (cooked value): bidi-js-template-escaped
- regular expression literal not checked (negative): bidi-js-regexp

### text.warning.bidi-ignore
- earlier comment in the fragment suppresses: bidi-ignore-earlier-comment
- later comment does not: bidi-ignore-later-comment
- ignore on the parent element: bidi-ignore-parent

## Static semantics: early errors ([[sec-text-early-errors]])

### html.text-placement
- one test per parent name: text-in-table, text-in-thead, expression-in-tbody (expression tag), text-in-tfoot, text-in-tr, text-in-colgroup, text-in-head, text-in-html, text-in-frameset
- through a block: text-in-tr-block
- white space only (negative): text-in-table-whitespace; decoded value is white space: text-in-table-entity-whitespace
- boundaries (component children, snippet body): text-in-table-component, text-in-table-snippet
- attribute values of the parent are not text (negative): placement-table-attributes-not-text
- server/hydrate: n/a (compile kinds compile for the client only; the check is at compile time)

## Runtime semantics: client ([[sec-text-runtime]])

### text.runtime.node
- static text: text-literal-gt-brace, text-server-escape
- backticks, `${`, backslashes (template-literal-like text): text-template-literal-chars

## Runtime semantics: server ([[sec-text-server]])

### text.server.escape
- `&` and `<` in text: text-server-escape
- markup in a textarea value: textarea-server-escape
- template-literal-like characters: text-template-literal-chars

## Syntax ([[sec-comments-syntax]])

### markup.comment.syntax
- `--` inside data, empty comment `<!---->`: comment-syntax

### markup.comment.unterminated
- no `-->`: comment-unterminated
- `<!-->`: comment-short
- eof right after `<!--` (unexpected_eof): eof-after-comment-open

## Runtime semantics ([[sec-comments-runtime]])

### markup.comment.removed
- no DOM node, no server output: comment-syntax (all modes)
- removed before white space processing: ws-comment-between-text

### markup.comment.preserved
- position and data, static: comment-preserved
- in a block branch, removed and re-created: comment-preserved-block
- data not decoded: charref-not-in-comment-style
- server/hydrate: n/a, the NOTE leaves server output of preserved comments unobserved
- inside noscript (not created on the client): comment-preserved-noscript

## svelte-ignore comments ([[sec-svelte-ignore]])

### markup.ignore.syntax
- positive: ignore-basic; no space after `<!--`: ignore-no-spaces
- negative (`svelte-ignore:`): ignore-not-colon

### markup.ignore.runes-list
- comma list: ignore-runes-list
- line feed after the comma: ignore-runes-list-newline
- list ends at the first code without comma, prose follows: ignore-runes-list-prose

### markup.ignore.legacy-list
- every word is a code: ignore-legacy-list
- dashed words also ignore the replacement: ignore-legacy-dashes
- legacy table word: ignore-legacy-table

### markup.ignore.unknown-code
- runes, one per unknown word: ignore-unknown-code, ignore-stacked-unknown-code
- before a top-level script element (EF): ignore-script-element-unknown-code
- legacy mode does not warn: ignore-unknown-code-legacy
- not evaluated (no node): ignore-trailing-unknown-code

### markup.ignore.legacy-code
- dashed form of a known code: ignore-legacy-code
- legacy table word in runes mode: ignore-legacy-table-runes

### markup.ignore.legacy-table
- legacy mode suppresses the table code: ignore-legacy-table
- runes mode reports legacy_code: ignore-legacy-table-runes

### markup.ignore.suppress
- element and its content: ignore-basic
- stacked comments (union): ignore-stacked
- own and inherited codes: ignore-inherited-union
- attributes and expressions of the node: ignore-legacy-table, attr-hydration-src-ignored (runtime)

### markup.ignore.text-between
- text and comments between: ignore-text-between, ignore-stacked
- an element between ends the effect: ignore-element-between
- script element followed by text then a node: ignore-script-element-following-node

### markup.ignore.not-siblings
- next sibling not covered: ignore-not-siblings, ignore-stacked
- siblings inside an ignored parent only inherit: ignore-inherited-union

### markup.ignore.script
- statement in the instance script: ignore-script
- expression tag starting with a JavaScript comment: ignore-js-comment-expression-tag

### markup.ignore.runtime
- hydration_attribute_changed (this chapter's runtime code): attr-hydration-src-ignored
- the other listed runtime codes: owned by their chapters (08-async, 04-state, 11-bindings, 06-props, 18-ssr-hydration)

### markup.ignore.script-element
- instance and module script: ignore-script-element, ignore-script-element-module
- only the last comment counts: ignore-script-element-last-comment
- text or a node between prevents it: ignore-script-element-text-between, ignore-script-element-node-between

### markup.ignore.parse-warnings
- element_implicitly_closed: autoclose-ignore-not-applied
- svelte_element_invalid_this: ignore-parse-warning-svelte-element
- script_unknown_attribute: owned by 01-source

### markup.ignore.no-node
- comment followed only by text: ignore-text-only-unknown-code
- comment at the end of a fragment: ignore-trailing-unknown-code

## Syntax ([[sec-expression-tag-syntax]])

### markup.expression-tag.syntax
- sequence expression, leading comment, white space: expression-tag-syntax
- `{//...` and `{/*...*/` start an expression: expression-tag-slash-comment

### markup.expression-tag.reserved-start
- one test per reserved start: expression-tag-reserved-hash, expression-tag-reserved-colon, expression-tag-reserved-at, expression-tag-reserved-slash
- near miss (`//`, `/*`): expression-tag-slash-comment

## Static semantics: early errors ([[sec-expression-tag-early-errors]])

### markup.expression-tag.empty
- `{}`: expression-tag-empty
- `{ }`: expression-tag-empty-space

## Static semantics ([[sec-expression-tag-static-semantics]])

## Runtime semantics: client ([[sec-expression-tag-runtime]])

### markup.expression-tag.stringify
- numbers, booleans, objects: expression-stringify
- toString vs valueOf (String hint) on client and server: expression-server-tostring

### markup.expression-tag.nullish
- initial: expression-stringify
- after update to null/undefined: expression-update

### markup.expression-tag.no-html
- markup in a string stays text: expression-no-html

### markup.expression-tag.update
- text node data updated, node kept: expression-update

### markup.expression-tag.static
- evaluated at instantiation: expression-static
- not updated by an assignment to a plain variable: expression-static-reassigned
- evaluation count of non-reactive expressions on other updates: n/a, implementation-defined (Annex E)

### markup.expression-tag.throws
- client, caught by a boundary: expression-throws
- server/hydrate: n/a, the harness compares thrown errors by Svelte error code; server boundaries are 16-special-elements

## Runtime semantics: server ([[sec-expression-tag-server]])

### markup.expression-tag.server
- escaped text run: expression-server
- String hint: expression-server-tostring

## Syntax ([[sec-elements-syntax]])

### markup.element.syntax
- start tag, content, end tag: element-syntax-basic
- end tag with white space: end-tag-whitespace

### markup.element.end-tag-whitespace
- white space accepted: end-tag-whitespace
- attribute or `/` rejected: end-tag-with-attribute, end-tag-with-slash

### markup.element.end-tag-case
- case mismatch does not close: end-tag-case-mismatch

## Element classification ([[sec-element-classification]])

### markup.classify.component-capitalized
- capitalized name is a component: classify-component-capitalized

### markup.classify.component-dotted
- lowercase dotted path is a component: classify-component-dotted

### markup.classify.custom-element
- uppercase with `-` is a regular element: classify-custom-element-uppercase

### markup.classify.special
- unknown `svelte:` name: classify-special-unknown
- known names: owned by 16-special-elements

### markup.classify.slot-shadowroot
- slot inside a declarative shadow root template is a DOM slot (all modes, no warning): classify-slot-shadowroot
- near miss without shadowrootmode (legacy slot, slot_element_deprecated): classify-slot-no-shadowroot

### markup.classify.regular
- lowercase unknown name, even with a binding of that name in scope: classify-regular-lowercase

## Static semantics: element names ([[sec-element-names]])

### markup.name.invalid
- empty: name-invalid-empty; `<` followed by space: text-lt-space
- leading digit, underscore, non-ASCII before `-`, quote, trailing `.`, two prefixes: name-invalid-digit, name-invalid-underscore, name-invalid-non-ascii, name-invalid-quote, name-invalid-trailing-dot, name-invalid-two-prefixes

### markup.name.valid-forms
- ASCII, prefixed, custom element with non-ASCII, `!`-prefixed: name-valid-forms

## Static semantics: warnings ([[sec-elements-warnings]])

### markup.warning.component-name-lowercase
- unused import (instance, module): component-name-lowercase, component-name-lowercase-module
- used import (negative): component-name-lowercase-used
- non-import binding (negative): component-name-lowercase-not-import

## Void elements ([[sec-void-elements]])

### markup.void.no-content
- every void name except command (HTML template, server output, updates after): void-elements-all, void-elements
- command: see markup.void.command
- `!doctype` any case: void-doctype
- `/>` and `>`: void-elements

### markup.void.end-tag
- end tag after a void start tag: void-end-tag
- end tag alone: void-end-tag-alone

### markup.void.case-sensitive
- `<bR>` needs an end tag: void-case-sensitive

### markup.void.command
- nodes after `<command>` rendered and updated, checked independently of their DOM position (client, hydrate: EF): void-command
- server output has no `</command>` and contains the nodes: void-command
- DOM position (sibling or child): n/a, implementation-defined (Annex E)

## Self-closing tags ([[sec-self-closing-tags]])

### markup.self-closing.empty
- regular element (`<span/>`) and custom element (`<x-a/>`), following content is a sibling: self-closing-empty
- each special production: raw text (`<script/>`, `<style/>`), `<textarea/>`, and every closable element (`<p/>`, `<li/>`, `<dt/>`, `<dd/>`, `<rt/>`, `<rp/>`, `<optgroup/>`, `<option/>`, `<thead/>`, `<tbody/>`, `<tfoot/>`, `<tr/>`, `<td/>`, `<th/>`): self-closing-empty-special

### markup.self-closing.space
- `/ >`: self-closing-space

### markup.warning.self-closing
- HTML and custom elements, prefixed unknown: self-closing-warning
- void, SVG, MathML, prefixed void (negative): self-closing-no-warning
- implicitly closed element ending with `/x` is not reported (EF; the reference warns, see NOTE): self-closing-implicit-close

## Raw text and escapable raw text elements ([[sec-raw-text-elements]])

### markup.raw-text.content
- script: raw-text-script-nested
- style (compile): raw-text-style-nested; runtime, not decoded: charref-not-in-comment-style

### markup.raw-text.unterminated
- missing end tag: raw-text-unterminated
- `</script >` is not the end tag: raw-text-end-tag-space

### markup.textarea.content
- markup not recognized, any case and attributes in the end tag: textarea-content-syntax
- `</textar`, `</textaread`, white space and line feeds before `>`: textarea-end-tag-forms

### markup.textarea.decoding
- chunks decoded as attribute values: textarea-decoding

### markup.textarea.block
- `{#`: textarea-block
- `{@`: textarea-special-tag

### markup.textarea.eof
- no end tag: textarea-eof

### markup.textarea.value-conflict
- content and value: textarea-value-conflict
- value without content (negative): textarea-value-no-content

## Runtime semantics: client ([[sec-elements-runtime]])

### markup.element.create
- tag name, namespace, content: element-syntax-basic
- fragments: 'tree': fragments-tree-markup

### markup.element.lowercase
- HTML lowercased, SVG case kept, client and server: element-lowercase
- SVG names of the adjustment table (foreignObject, linearGradient, textPath), lowercase MathML names (mi, annotation-xml), all modes: element-case-foreign
- upper-case SVG names outside the table and upper-case MathML names (`<fooBar>`, `<mI>`): n/a, implementation-defined (Annex E)
- fragments: 'tree': fragments-tree-markup

### markup.element.destroy
- element in a removed branch: element-destroy
- script element at the start, end and as only node of a branch (re-created script): element-script-destroy

### markup.element.noscript
- client empty, server with content: element-noscript
- fragments: 'tree': fragments-tree-markup

### markup.element.noscript-hydrate
- adopted as is, hydration continues: element-noscript-hydrate

### markup.element.is-static
- customized built-in element (with spread too): element-is-static
- expression or spread `is`: n/a, implementation-defined (Annex E)

### markup.element.script
- raw text content: raw-text-script-nested
- created, removed and re-created with its branch: element-script-destroy
- execution: n/a, implementation-defined (Annex E); jsdom of the harness does not run scripts

## Runtime semantics: server ([[sec-elements-server]])

### markup.element.server
- start tag, lowercase name, void without end tag, noscript content: element-lowercase, void-elements, void-elements-all, element-noscript

### markup.element.server-raw
- nested script verbatim: raw-text-script-nested

## Implicitly closed elements ([[sec-implicitly-closed-elements]])

### html.autoclose.start-tag
- one test per row of the table: autoclose-li, autoclose-dt-dd, autoclose-p-all (every name closing p), autoclose-p-by-div, autoclose-p-by-pre, autoclose-p-by-ul, autoclose-ruby, autoclose-optgroup, autoclose-option, autoclose-thead-tbody, autoclose-tfoot, autoclose-table-sections, autoclose-tr, autoclose-td-th, autoclose-table-parts
- near miss (`p` not closed by a name outside the table): autoclose-p-near-miss

### html.autoclose.direct-only
- closing start tag inside a nested element: autoclose-direct-only
- inside a block (client only, see test): autoclose-direct-only-block
- block close does not close the li: autoclose-li-block-close

### html.autoclose.warning-start
- one warning per implicit close: autoclose-li, autoclose-p-all, autoclose-td-th, autoclose-tr, autoclose-thead-tbody, autoclose-tfoot, autoclose-optgroup

### html.autoclose.end-tag
- closes nested elements: autoclose-end-tag
- end tag of the element enclosing a component: autoclose-end-tag-component

### html.autoclose.end-tag-error
- nothing open: autoclose-end-tag-error
- a block is reached: autoclose-end-tag-error-block
- case mismatch: end-tag-case-mismatch
- lastAutoClosed cleared when its parent closes (HandleEndTag step 5): autoclose-end-tag-error-after-reset
- lastAutoClosed cleared by the next end tag when a block end closed the parent: autoclose-end-tag-error-after-block-and-end-tag
- slot and title elements are not regular elements: autoclose-end-tag-error-slot, autoclose-end-tag-error-title

### html.autoclose.end-tag-error-autoclosed
- direct: autoclose-end-tag-error-autoclosed
- nested: autoclose-end-tag-error-autoclosed-nested
- boundary (parent closed, so not this code): autoclose-end-tag-error-after-reset

### html.autoclose.warning-end
- one warning per element closed: autoclose-end-tag
- no warning for the element named by lastAutoClosed: autoclose-end-tag-error-autoclosed-nested
- the end tag of a textarea does not clear lastAutoClosed, that of a regular element does: autoclose-raw-text-end-tag, autoclose-regular-end-tag-resets
- not suppressible by svelte-ignore: autoclose-ignore-not-applied
- implicitly closed p with `/x` content (EF): self-closing-implicit-close

### html.autoclose.unclosed
- regular element: element-unclosed
- closable element at the end: element-unclosed-closable, autoclose-p-near-miss

## Content restrictions ([[sec-content-restrictions]])

### html.placement.parent
- one test per only entry: placement-parent-colgroup-only, placement-parent-frameset-only, placement-parent-head-only, placement-parent-html-only, placement-parent-table-only, placement-parent-tbody-only, placement-parent-tfoot-only, placement-parent-thead-only, placement-parent-tr-only
- direct entries: placement-parent-li-in-li, placement-parent-tbody, placement-parent-tfoot, placement-parent-tr, placement-parent-thead
- IsValidChild step 5 names: placement-parent-body, placement-parent-caption, placement-parent-col, placement-parent-colgroup, placement-parent-frame, placement-parent-frameset, placement-parent-head, placement-parent-html, placement-parent-td-in-div, placement-parent-th, placement-parent-tr-in-table
- allowed children (negative): placement-only-allowed; parent without entry (select): placement-select-children
- IsValidChild step 2 (template): placement-template

### html.placement.ancestor
- one test per descendant entry: placement-ancestor-a, placement-ancestor-button, placement-ancestor-dt, placement-ancestor-form, placement-ancestor-heading, placement-ancestor-optgroup, placement-ancestor-option, placement-ancestor-p, placement-ancestor-rt
- reset by dl (negative): placement-ancestor-reset
- reset only by a dl below the dd: placement-ancestor-dd-reset-above, placement-dt-div-no-reset
- custom element stops the reset search: placement-dt-custom-element-reset

### html.placement.block-warning
- parent check through a block: placement-block-warning
- ancestor check through a block: placement-block-warning-ancestor
- behavior at runtime of such content: autoclose-direct-only-block

### html.placement.custom-elements
- custom child or parent (negative): placement-custom-element-child
- custom ancestor does not stop descendant checks: placement-custom-element-ancestor
- custom element in the dt/dd reset search: placement-dt-custom-element-reset

### html.placement.template
- tr directly in template: placement-template

### html.placement.top-level
- lone td at the top level: placement-top-level

### html.placement.boundary
- component children: placement-boundary-component
- snippet block: placement-boundary-snippet, text-in-table-snippet
- svelte:boundary does not end the walk: placement-boundary-svelte-boundary

### html.placement.ssr-dev
- invalid child across a component (a head script contains the code; the message wording is not checked): placement-ssr-dev
- invalid against an ancestor above the parent: placement-ssr-dev-ancestor
- valid nesting with several ancestors is not reported: placement-ssr-dev-ancestor-valid
- prod mode does not report: placement-ssr-prod
- client/hydrate: n/a, server rendering only; message text and deduplication implementation-defined (Annex E)

## Syntax ([[sec-attributes-syntax]])

### attr.syntax.separator
- no white space after a quoted value and after `}`: attr-separator

### attr.syntax.comments
- line and block comments between attributes: attr-comments

### attr.syntax.name
- name extends over `<`, backtick and `,`, client, server and hydrate: attr-name-extent
- `<` and backtick after an unquoted value start a name: attr-value-unquoted-lt-backtick

### attr.syntax.equals-whitespace
- white space around `=`: attr-separator
- `=` followed by white space and `>`: attr-value-empty-after-space

### attr.syntax.quote-without-equals
- name directly followed by a quote: attr-quote-without-equals
- after white space: attr-quote-after-space

### attr.syntax.directive-precedence
- unknown prefix is an attribute: attr-unknown-prefix
- directive prefixes: owned by 11-directives chapters

### attr.syntax.shorthand
- `{name}` equals `name={name}`: attr-shorthand

### attr.syntax.shorthand-invalid
- empty `{}`: attr-shorthand-empty
- literal: attr-shorthand-literal
- reserved word: attr-shorthand-reserved
- member expression: attr-shorthand-not-identifier
- unclosed: attr-shorthand-unclosed

### attr.syntax.spread
- spread attribute: attr-spread-syntax
- unclosed spread: attr-spread-unclosed

## Attribute values ([[sec-attribute-values]])

### attr.value.quoted
- both quotes, other quote and markup characters inside: attr-value-quoted

### attr.value.unquoted
- white space, `>`, `/>` (and `/` not followed by `>` kept): attr-value-unquoted
- `<` and backtick (end the value, start the next name): attr-value-unquoted-lt-backtick
- `"`, `'`, `=` (end the value; the start tag is then a syntax error): attr-value-unquoted-double-quote, attr-value-unquoted-single-quote, attr-value-unquoted-equals

### attr.value.slash
- `name=/>`: attr-value-slash

### attr.value.empty-unquoted
- `a=>`: attr-value-empty-unquoted
- `a= >`: attr-value-empty-after-space

### attr.value.expression
- expression chunks in quoted and unquoted values: attr-value-expression

### attr.value.block
- `{#`: attr-value-block
- `{@`: attr-value-special-tag

### attr.value.eof
- unterminated value: eof-in-attribute-value

## Static semantics: early errors ([[sec-attributes-early-errors]])

### attr.duplicate
- plain attributes: attr-duplicate
- shorthand vs attribute: attr-duplicate-shorthand
- bind: vs attribute: attr-duplicate-bind
- class: and style: directives: attr-duplicate-class-directive, attr-duplicate-style-directive
- component: attr-duplicate-component
- near misses (case, class vs class:, spreads, `this`): attr-duplicate-near-miss, attr-duplicate-this
- server/hydrate: n/a (compile kinds compile for the client only; the check is at compile time)

### attr.name.invalid
- one test per forbidden code point: attr-name-invalid-caret, attr-name-invalid-char (`$`), attr-name-invalid-at, attr-name-invalid-percent, attr-name-invalid-ampersand, attr-name-invalid-hash, attr-name-invalid-question, attr-name-invalid-bang, attr-name-invalid-pipe, attr-name-invalid-open-paren, attr-name-invalid-close-paren, attr-name-invalid-open-bracket, attr-name-invalid-close-bracket, attr-name-invalid-brace (`{`), attr-name-invalid-closing-brace, attr-name-invalid-star, attr-name-invalid-plus, attr-name-invalid-tilde, attr-name-invalid-semicolon
- leading digit, `-`, `.`: attr-name-invalid-digit, attr-name-invalid-dash, attr-name-invalid-dot
- svelte:element: attr-name-invalid-svelte-element
- valid names (negative): attr-name-valid; components are not checked: attr-name-component-not-checked
- server/hydrate: n/a (compile kinds compile for the client only; the check is at compile time)

### attr.unquoted-sequence
- text then expression: attr-unquoted-sequence
- two expressions: attr-unquoted-sequence-two-expressions
- expression then a stray `}`: attr-unquoted-sequence-trailing-brace
- legacy mode accepted (runtime): attr-unquoted-sequence-legacy
- svelte:element: attr-unquoted-sequence-svelte-element
- component: attr-unquoted-sequence-component

### attr.sequence-expression
- unquoted: attr-sequence-expression
- quoted single chunk: attr-sequence-expression-quoted
- parenthesized (runtime): attr-sequence-expression-parenthesized
- several chunks not checked: attr-sequence-expression-chunks
- svelte:element: attr-sequence-expression-svelte-element
- components: owned by 15-components (component.attr.sequence-expression)

## Static semantics: warnings ([[sec-attributes-warnings]])

### attr.warning.illegal-colon
- regular element: attr-illegal-colon, attr-unknown-prefix
- components and svelte:self: attr-illegal-colon-component
- xmlns:, xlink:, xml: (negative, element and component): attr-illegal-colon-near-miss, attr-illegal-colon-component

### attr.warning.property-name
- className and htmlFor: attr-property-name
- on svelte:element: attr-property-name-svelte-element

### attr.warning.avoid-is
- is attribute: attr-avoid-is
- on svelte:element: attr-avoid-is-svelte-element

### attr.warning.quoted
- component: attr-quoted-component
- svelte:self and svelte:component: attr-quoted-svelte-self-component
- custom element by name: attr-quoted-custom-element; by is attribute: attr-quoted-is-attribute
- regular element, svelte:element (negative): attr-quoted-regular-element, attr-quoted-svelte-element
- several chunks (negative): attr-quoted-is-attribute
- legacy mode (negative): attr-quoted-legacy

## Attribute value evaluation ([[sec-attribute-value-evaluation]])

### attr.eval.single-expression
- quoted and unquoted, not stringified: attr-eval-single-expression

### attr.eval.concatenation
- values known at compile time: attr-eval-concatenation
- values not known at compile time (null, undefined, numbers, objects, arrays), client and server: attr-eval-concatenation-dynamic
- with state updates: attr-value-expression
- template-literal-like text chunks: text-template-literal-chars
- objects with differing toString/valueOf: n/a, implementation-defined (Annex E)

### attr.eval.text
- decoded text: charref-attribute-without-semicolon

## Runtime semantics: client ([[sec-attribute-runtime-client]])

### attr.runtime.static-name-exact
- other spelling of defaultValue is a content attribute: attr-static-name-exact (client only, see test)
- exception: lowercase `defaultvalue` on a select is applied as defaultValue: form-default-value-select
- the same without another dynamic part of the select, next to dynamic and in static content (EF): select-default-value-lowercase, select-default-value-lowercase-static

### attr.runtime.static
- static and boolean-without-value attributes: attr-static
- static selected on an option with a spread on the select: select-spread-option-selected
- fragments: 'tree': fragments-tree-markup
- custom elements are excluded: attr-static-custom-element

### attr.runtime.nullish-removed
- initial and on update: attr-nullish-removed
- spread properties overriding with null/undefined: attr-spread-null-overrides
- hydration with client value nullish: attr-hydration-mismatch-repaired
- xlink attributes (EF): attr-xlink-nullish
- spread value null of a progress element (EF): attr-spread-progress-value-null

### attr.runtime.stringified
- false and 0: attr-stringified

### attr.runtime.boolean
- true/false/1/null/string: attr-boolean
- empty String expression (EF in server mode): attr-boolean-empty-string
- every boolean attribute name, client property and server output: attr-boolean-names-table
- uppercase spellings, update: attr-boolean-uppercase-update
- update: attr-boolean-update
- property without content attribute (indeterminate): attr-boolean-indeterminate

### attr.runtime.property
- hidden, translate, draggable, spellcheck: attr-property-reflection
- with spread attributes: attr-hidden-translate-spread
- srcObject (non-reflected property): attr-src-object
- properties of the boolean and alias names: attr-boolean-names-table

### attr.runtime.case
- HTML lowercased, SVG preserved: attr-case-html
- alias table spellings: attr-alias-case
- spread property names: attr-spread-casing
- names written in a case the HTML parser adjusts (viewbox): n/a, implementation-defined (Annex E)

### attr.runtime.xlink
- xlink:href in the XLink namespace: attr-xlink
- static, on SVG and HTML elements: attr-xlink-static
- nullish values (EF): attr-xlink-nullish
- namespaces of static attributes with `fragments: "tree"` (EF): attr-foreign-namespace-fragments-tree

### attr.runtime.update
- attribute updated: attr-nullish-removed, attr-boolean-update, attr-boolean-uppercase-update
- unchanged value not re-applied (user edits kept): attr-value-not-reapplied
- hydration takes the client value: attr-hydration-mismatch-repaired

### attr.runtime.value-property
- value property, nullish to empty String, static value is the default: attr-value-property
- undefined initially, String, null, String, undefined: attr-value-nullish-cycle
- hydration removes the server value attribute: attr-hydration-remove-defaults
- types whose property reflects the attribute: attr-value-property-reflecting
- initially nullish with a default value, progress: attr-value-nullish-initial
- empty String with a default value (EF): attr-value-empty-with-default

### attr.runtime.value-progress
- progress value 0: progress-value-zero
- li and meter value 0 (EF): attr-value-zero

### attr.runtime.checked-property
- checked property, default left unchanged: attr-checked-property, attr-hydration-remove-defaults

### attr.runtime.selected
- add and remove: attr-selected

### attr.runtime.default-value
- defaultValue with a text-only value attribute, update (client, hydrate): attr-default-value
- defaultChecked with checked, update (client, hydrate): attr-default-checked
- textarea with content, update (client, hydrate): attr-default-value-textarea

### attr.runtime.default-value-plain
- follows the default, initially and on update: attr-default-value-plain

### attr.runtime.autofocus
- truthy, static: attr-autofocus
- falsy (expression and literal): attr-autofocus-falsy
- spread property: attr-autofocus-spread
- another element already focused (by an attachment during mounting): attr-autofocus-other-focused
- hydrate: all the tests above run in hydrate mode too
- server: n/a, focus is not part of the server output (the tests run in server mode but check nothing)

### attr.runtime.muted
- static and false, client and hydrate: attr-muted
- update, and from a spread: attr-muted-update

### attr.runtime.event-not-attribute
- on* expression attributes: attr-event-not-attribute
- spread on* in any case on HTML, SVG, MathML and custom elements: attr-spread-event-case-insensitive, attr-event-not-attribute

### attr.runtime.event-uppercase
- ONCLICK expression is an ordinary attribute, client and server: attr-event-uppercase
- on an SVG element the case is kept: attr-event-uppercase-svg

### attr.runtime.hydration-remove-defaults
- input value/checked and textarea: attr-hydration-remove-defaults
- a checked attribute without a value stays (EF): attr-hydration-keep-static-checked

### attr.runtime.hydration-src
- img src: attr-hydration-src
- srcset with different candidates: attr-hydration-srcset
- link href (and a href, which is updated): attr-hydration-link-href
- prod mode: attr-hydration-src-prod
- same URL, other spelling: attr-hydration-src-same-url

### attr.runtime.hydration-src-warning
- dev warning: attr-hydration-src, attr-hydration-srcset, attr-hydration-link-href
- same URL / same candidates (negative): attr-hydration-src-same-url
- prod (negative): attr-hydration-src-prod
- svelte-ignore: attr-hydration-src-ignored

## Spread attributes ([[sec-spread-attributes]])

### attr.spread.merge
- last wins: attr-spread-last-wins, attr-spread-syntax
- null overriding an earlier attribute: attr-spread-null-overrides
- attribute without a value next to a spread attribute: attr-no-value-spread

### attr.spread.removed
- property disappears: attr-spread-update
- hydration: attr-hydration-mismatch-repaired
- value of an element that is not a form control (EF): attr-spread-value-removed

### attr.spread.input-clear
- value and checked set then undefined, with and without defaultValue/defaultChecked; undefined from the start: attr-spread-input-clear
- value and checked that become null after being absent (EF): attr-spread-input-default-kept
- value undefined before and after an update of another property (EF): attr-spread-input-undefined-unchanged

### attr.spread.input-type-first
- value before and after type in the merged object, initial and update: attr-spread-input-type-first

### attr.spread.update
- recomputed: attr-spread-update
- unchanged properties not re-applied: attr-value-not-reapplied
- hidden updated with a spread: attr-hidden-translate-spread

### attr.spread.boolean
- false/true through the property: attr-spread-boolean
- any case: attr-spread-casing
- muted: attr-muted-update

### attr.spread.boolean-string
- spread property with the empty String present, server `name=""`: attr-spread-boolean-empty-string
- non-spread attribute whose expression is the empty String, on an element with a spread (present, unlike attr-boolean-empty-string): attr-spread-boolean-empty-string
- selected and autofocus with the empty String (EF): attr-spread-empty-selected-autofocus

### attr.spread.skipped
- functions and `$$` names: attr-spread-skipped
- functions for class, style, value and names with a property (EF): attr-spread-function-property

### attr.spread.value
- value property: attr-spread-value, attr-spread-input-clear

## Runtime semantics: server ([[sec-attribute-runtime-server]])

### attr.server.serialize
- non-String values: attr-stringified
- object value of a non-reflected property: attr-src-object

### attr.server.boolean
- literal and expression values: attr-boolean, attr-boolean-empty-string (EF in server mode)
- every boolean attribute name: attr-boolean-names-table
- spread: attr-spread-boolean-empty-string

### attr.server.nullish
- omitted: attr-server-escape, attr-spread-null-overrides

### attr.server.escape
- quotes, ampersands, `<` in values: attr-server-escape
- spread values and objects converted with ToString: attr-server-escape-spread

### attr.server.spread
- invalid names omitted: attr-spread-server-invalid-name
- functions, `$$`: attr-spread-skipped
- event names in any case: attr-spread-event-case-insensitive
- lowercased names: attr-spread-casing
- defaultValue/defaultChecked: attr-server-default-value-spread

### attr.server.default-value
- attributes: attr-server-default-value
- spread forms, value/checked in another case: attr-server-default-value-spread

### attr.server.hidden
- until-found and other values: attr-server-hidden
- with a spread: attr-hidden-translate-spread

### attr.runtime.alias-case
- READONLY, REQUIRED, FORMNOVALIDATE: attr-alias-case
- other boolean names: attr-boolean-uppercase-update
- srcObject/srcobject: attr-src-object
- defaultValue and DEFAULTVALUE on the server: attr-default-value-server-case

### attr.server.translate
- true/false: attr-property-reflection
- spread: attr-hidden-translate-spread

## The class attribute ([[sec-class-attribute]])

### attr.class.quoted-expression
- array/object in quotes: class-quoted-expression
- default hint: class-default-hint

### attr.class.string
- string value: class-string

### attr.class.static-empty
- class="" vs class: class-static-empty, class-empty-server-forms (EF in server mode)
- on SVG: class-svg-static-empty
- without a value next to a spread attribute (class `true`): attr-no-value-spread

### attr.class.nullish
- initial and update: class-nullish
- empty literal (EF in server mode): class-empty-literal
- SVG: class-svg-static-empty

### attr.class.object
- keys in order: class-object
- empty key: class-object-empty-key
- regular expression literal (not converted): class-regular-expression-literal

### attr.class.array
- nested, falsy skipped: class-array, class-quoted-expression

### attr.class.falsy-primitive
- false and 0: class-falsy-primitive

### attr.class.update
- recomputed: class-update

### attr.class.svg
- class attribute on SVG: class-svg, class-svg-static-empty

### attr.class.server
- all value forms: class-string, class-object, class-quoted-expression, class-default-hint, class-empty-server-forms (EF in server mode), class-empty-literal (EF in server mode)

### attr.class.spread
- spread class converted: class-spread

## The style attribute ([[sec-style-attribute]])

### attr.style.string
- cssText: style-string

### attr.style.nullish
- initial and update: style-nullish

### attr.style.update
- replaced: style-nullish

### attr.style.server
- string and nullish: style-string, style-nullish
- empty String with spread or known at compile time: n/a, implementation-defined (Annex E)

### markup.whitespace.trim-edges
- root, element, block branch: ws-trim-edges
- each branches, after an expression tag at the end of an element: ws-each-block-text

### markup.whitespace.collapse-between
- between elements and text: ws-collapse-between
- comment removed first: ws-comment-between-text
- snippet block removed first: ws-snippet-removed
- run split by one and by two comments: ws-comments-split-run
- between an expression tag and an element: ws-expression-tag-neighbours

### markup.whitespace.interior
- inside text and next to expression tags: ws-interior
- values of expression tags not trimmed: ws-each-block-text
- next to an expression tag, with the exceptions at an edge and before an element: ws-expression-tag-neighbours

### markup.whitespace.nbsp
- nbsp kept: ws-nbsp

### markup.whitespace.removable
- select, datalist, table, tbody, thead, tfoot, tr, colgroup, svg and g: ws-removable
- ul (not removable): fragments-tree-markup

### markup.whitespace.svg-text
- text and tspan: ws-svg-text

### markup.whitespace.pre
- pre and nested elements: ws-pre
- with dynamic content: ws-pre-newline-dynamic

### markup.whitespace.pre-newline
- pre and textarea, CRLF: ws-pre-newline
- only the first line feed, dynamic content, update, empty pre: ws-pre-newline-dynamic
- fragments: 'tree': fragments-tree-markup
- after a removed comment: ws-pre-comment-before-newline

### markup.whitespace.preserve-option
- preserveWhitespace: ws-preserve-option

### markup.whitespace.server
- same output: ws-server, ws-snippet-removed

## Static semantics: element classification ([[sec-namespace-classification]])

### ns.svg-names
- SVG element names, case-sensitive: ns-svg-children

### ns.svg-a-title
- a and title inside svg: ns-svg-a-title
- through blocks: ns-svg-a-title-block

### ns.svg-a-children
- top-level a with SVG child: ns-svg-a-children (client only)
- snippet: ns-svg-a-snippet
- component children: ns-svg-a-component-children
- HTML children or only an svg child (negative): ns-a-html-children

### ns.mathml-names
- MathML names: ns-mathml
- component root of MathML elements: ns-root-inferred-mathml-component

## Static semantics: namespace of a fragment ([[sec-fragment-namespace]])

### ns.element
- ElementNamespace: ns-svg-children

### ns.children-svg
- children of svg: ns-svg-children, fragments-tree-markup

### ns.foreign-object
- foreignObject children HTML: ns-foreign-object, fragments-tree-markup
- snippet rendered in foreignObject: ns-snippet-foreign-object

### ns.children-mathml
- children of math: ns-mathml, fragments-tree-markup

### ns.children-html
- rect in div: ns-children-html
- a with HTML children: ns-a-html-children

### ns.root-inferred
- component root of SVG elements: ns-root-inferred
- HTML root: ns-root-inferred-html
- block branch: ns-block-branch (client only)
- MathML component root with blocks: ns-root-inferred-mathml-component
- snippet body: ns-snippet-foreign-object
- component children: ns-svg-a-component-children

### ns.option
- namespace option used when nothing decides: ns-option

### ns.svg-root-element
- svg and math at the top level: ns-svg-children, ns-math-after-svg (EF in client mode), ns-svg-in-math (EF, client mode only), ns-svg-in-math-hydrate (hydrate)

### ns.nested-foreign
- math in svg, svg in math: ns-nested-foreign, ns-nested-foreign-math

## Runtime semantics: server ([[sec-namespaces-server]])

### ns.server-case
- SVG case kept, HTML lowercased: attr-case-html

## The textarea element ([[sec-textarea-value]])

### html.textarea.static-content
- single text node: textarea-content-syntax

### html.textarea.dynamic-content
- value property, update: textarea-dynamic-content
- decoding: textarea-decoding
- server escaping: textarea-server-escape

### html.textarea.value-attribute
- value attribute: textarea-value-attribute

### html.textarea.server
- value as content: textarea-value-attribute
- leading line feed: textarea-server-newline, textarea-server-newline-dynamic (EF in server mode)
- escaped: textarea-server-escape

### html.textarea.server-default-value
- defaultValue as content (EF in server mode): textarea-server-default-value

## The select and option elements ([[sec-select-option-value]])

### html.option.value
- value property and original value: option-value
- nullish values (attribute, spread): option-value-nullish

### html.option.implicit-value
- single expression tag: option-implicit-value

### html.select.value
- SameValue match: option-value
- no match (text-only value), on the client and after hydration: select-value-no-match
- NaN, -0, state proxies, hydration applies the client rule: select-value-same-value
- null (static and reactive) and an update to undefined select nothing, also over a `selected` option; hydration: select-value-undefined
- undefined when the select is created: n/a, implementation-defined (Annex E)
- value set later than its options exist (options created by a block): select-lazy-options
- value and defaultValue together (value wins the selection): select-default-value-with-value
- step 6 of ApplyAttribute does not apply to select (the value property is not assigned): select-multiple-invalid-number (EF), select-multiple-invalid-nullish (EF)

### html.select.value-update
- value change with the options unchanged (a to b), then to a value without option: select-value-update
- options change alone (option with the value added, then removed) for an expression value: select-value-update
- options created later for an unchanged value: select-lazy-options
- text-only value and option changes: n/a, implementation-defined (Annex E)

### html.select.multiple-value
- array selects exactly its members, update to another array, to an empty array, options change: select-multiple-value-array
- server output (selected options), hydration: select-multiple-value-array
- spread value array in a child component, legacy mode, update: select-multiple-spread

### html.select.multiple-nullish
- static null and undefined, update from an array to null and to undefined, no warning (dev), client and hydrate (EF): select-multiple-invalid-nullish

### html.select.multiple-invalid
- string value matching the selected option, dev warning, client and hydrate: select-multiple-invalid
- number value, selection kept, client and hydrate (EF): select-multiple-invalid-number
- prod, the warning is still emitted, selection kept, client and hydrate (EF): select-multiple-invalid-prod
- null and undefined do not warn (near miss): select-multiple-invalid-nullish (EF for the selection)
- server: n/a, the warning is a client runtime warning and server output has no selection for a non-array value

### html.select.spread
- spread without value: selection kept on creation and when options are added and removed (legacy): select-spread-preserve-selection
- spread with value undefined on creation: select-spread-preserve-selection
- spread with an array value for multiple, update: select-multiple-spread

### html.select.default-value
- dynamic, multiple, update moves the selected attributes, not the selection: select-default-value, select-default-value-with-value
- static: select-default-value-static
- static lowercase `defaultvalue` on select (applied, not a content attribute): form-default-value-select
- value={null} with defaultValue (nothing selected, defaults follow updates): select-default-value-preserve-selection
- default whose option is created later: select-default-value-preserve-selection, form-default-value-select
- user selection survives default changes and option additions: select-default-value-preserve-selection, form-default-value-select
- form reset restores the default, the changed default, a cleared (undefined) multiple default: form-default-value-select
- static defaultValue after a spread defaultValue wins: form-default-value-select
- with bind:value: n/a here, see bind.select.default-value (11-bindings)

### html.select.server
- selected options: select-server

### html.select.server-compare
- IsStrictlyEqual: select-server-same-value
- SameValueZero for multiple: select-server-nan-multiple
- text content value: select-server-option-text
- complex content: n/a, implementation-defined (Annex E)

## Customizable select ([[sec-customizable-select]])

### html.customizable-select.rich
- rich content on a host without support, hydration recreates it: customizable-select
- static rich content in several options, nodes after the select kept: option-rich-content-static
- dynamic rich content, hydration continues after it and updates the following nodes: option-rich-content-continues
- host with support: n/a, the harness DOM (jsdom) has no support

### html.customizable-select.selectedcontent
- host without support: customizable-select-selectedcontent
- host with support (clone, outside select, optgroup content, hydration): n/a, unreachable in the harness (Annex G)

## The template element ([[sec-template-element]])

### html.template.content
- static content: template-content
- expression and block updated inside the contents: template-content-update
- fragments: 'tree': fragments-tree-markup

### html.template.no-placement-check
- tr in template: placement-template

## The pre element ([[sec-pre-element]])
## Svelte test samples in scope

Samples of `packages/svelte/tests` at tag `svelte@5.59.2` whose subject is this chapter. "ported" means a test of this folder was written from the sample (same construct, observable result checked here); "covered" means an existing test of this folder already checks the same facet; "n/a" gives the reason.

### Ported in this revision

- runtime-runes/attribute-boolean-case-insensitivity: attr-boolean-uppercase-update
- runtime-runes/attribute-spread-casing: attr-spread-casing
- runtime-runes/attribute-spread-hidden, server-side-rendering/attribute-spread-hidden: attr-hidden-translate-spread
- runtime-runes/attribute-spread-input, runtime-legacy/spread-element-input-value-undefined: attr-spread-input-clear
- runtime-runes/input-type-before-value-spread: attr-spread-input-type-first
- runtime-runes/attribute-spread-uppercase-on: attr-spread-event-case-insensitive
- runtime-runes/autofocus-with-call: attr-autofocus-spread, attr-autofocus-falsy
- runtime-runes/form-default-value-spread, form-default-value-from-spread, form-default-checked-radio-spread, server-side-rendering/input-default-value: attr-server-default-value-spread
- runtime-runes/invalid-html-ssr-ancestor: placement-ssr-dev-ancestor, placement-ssr-dev-ancestor-valid
- runtime-runes/muted-without-bind-works: attr-muted-update
- runtime-runes/nested-script-tag, runtime-browser/sole-script-tag: element-script-destroy
- runtime-runes/select-multiple-invalid-value: select-multiple-invalid, select-multiple-invalid-number, select-multiple-invalid-prod, select-multiple-invalid-nullish
- runtime-runes/select-spread-option-selected, runtime-legacy/select-options-spread-attributes: select-spread-option-selected
- runtime-runes/select-default-value-preserve-selection: select-default-value-preserve-selection (the selects without bind:value; the bind:value ones belong to bind.select.default-value, 11-bindings)
- runtime-runes/select-default-value-single-observer: select-default-value-with-value, select-default-value-static (the observable part: value wins the selection, defaultValue sets the selected attribute; the number of MutationObservers is not observable behavior)
- runtime-runes/form-default-value-select: form-default-value-select (the selects without bind:value, including the static lowercase `defaultvalue`; the bind:value ones belong to 11-bindings)
- runtime-runes/value-attribute-null-undefined: attr-value-nullish-cycle
- runtime-legacy/select-multiple-spread: select-multiple-spread
- runtime-legacy/select-spread-preserve-selection: select-spread-preserve-selection
- runtime-legacy/select-lazy-options: select-lazy-options (the value attribute; the bind:value select belongs to 11-bindings)
- hydration/option-rich-content-continues: option-rich-content-continues
- hydration/option-rich-content-static: option-rich-content-static
- runtime-runes/select-falsy-value: select-value-same-value
- runtime-runes/svg-namespace-if-block, svg-namespace-if-block-2, svg-namespace-if-block-3: ns-svg-a-title-block
- runtime-runes/svg-namespace-infer-a-tag, html-namespace-infer-a-tag: ns-a-html-children, ns-svg-a-component-children
- runtime-runes/mathml-namespace-infer: ns-root-inferred-mathml-component
- runtime-runes/video-src-object: attr-src-object
- runtime-runes/value-attribute-isolated-update, value-attribute-isolated-update-spread, runtime-legacy/ignore-unchanged-attribute: attr-value-not-reapplied
- runtime-runes/each-text-template, runtime-legacy/escape-template-literals, server-side-rendering/attribute-template-literal-sanitization: text-template-literal-chars
- runtime-runes/each-whitespace: ws-each-block-text
- runtime-runes/snippet-whitespace: ws-snippet-removed
- runtime-runes/pre-no-content, hydration/pre-first-node-newline: ws-pre-newline-dynamic
- runtime-runes/nullish-empty-string, runtime-legacy/spread-element-removal: attr-spread-null-overrides
- runtime-legacy/attribute-boolean-indeterminate: attr-boolean-indeterminate
- runtime-legacy/attribute-empty-svg, runtime-legacy/svg-class: class-svg-static-empty
- runtime-legacy/preserve-comments: comment-preserved-block
- runtime-legacy/template: template-content-update
- runtime-legacy/html-entities, html-entities-inside-attributes: charref-named-table
- server-side-rendering/attribute-escape-quotes-spread-2, attribute-escaped-quotes-spread: attr-server-escape-spread
- server-side-rendering/textarea-children, option-body-escaped: textarea-server-escape
- hydration/element-attribute-changed, element-attribute-removed, element-attribute-added: attr-hydration-mismatch-repaired
- hydration/repair-mismatched-a-href, ignore-mismatched-href: attr-hydration-link-href
- hydration/img-src-mismatch: attr-hydration-src-prod, attr-hydration-srcset
- validator/attribute-invalid-name (all forms): attr-name-invalid-* (one per code point), attr-name-invalid-svelte-element
- validator/component-name-lowercase: component-name-lowercase-not-import
- validator/attribute-illegal-colon: attr-illegal-colon-component
- validator/attribute-quoted (component, svelte:self, is): attr-quoted-svelte-self-component, attr-quoted-is-attribute, attr-quoted-svelte-element
- validator/ignore-* (stacked and inherited): ignore-stacked, ignore-inherited-union, ignore-runes-list-newline
- validator/invalid-node-placement-* text cases: text-in-thead, text-in-tfoot, text-in-tr, text-in-colgroup, text-in-head, text-in-html, text-in-frameset, text-in-table-snippet
- compiler-errors/unclosed-attribute-self-close-tag, attribute-unquoted-sequence: attr-unquoted-sequence-trailing-brace, attr-value-empty-after-space
- parser-legacy/implicitly-closed-li-block: autoclose-li-block-close
- parser-legacy/textarea-end-tag, textarea-children: textarea-end-tag-forms
- parser-legacy/comment-with-ignores, javascript-comments: ignore-js-comment-expression-tag

### Covered by earlier tests of this folder

- parser-legacy and parser-modern samples of elements, attributes, comments, entities, self-closing and void elements, whitespace: the AST shape is not observable; the observable parts are covered by the syntax tests above (element-syntax-basic, attr-*, charref-*, comment-*, void-*, ws-*).
- server-side-rendering attribute-boolean, attribute-dynamic, attribute-static, comment, comment-preserve, dynamic-text, dynamic-text-escaped, empty-boolean-attribute-object, empty-elements-closed, entities, select-*, spread-attributes*, static-*, textarea-value: attr-boolean, attr-server-escape, comment-syntax, expression-server, attr-boolean-empty-string, void-elements, charref-named, select-server*, attr-spread-*, textarea-value-attribute.
- hydration claim-*, dynamic-text-*, element-attribute-unchanged*, input-*-sibling, input-value-changed, noscript, script, surrounding-whitespace, text-*, top-level-text, whitespace-at-block-start: expression-update, attr-hydration-remove-defaults, element-noscript-hydrate, ws-trim-edges, fragments-tree-markup.
- runtime-legacy attribute-* (casing, dynamic, empty, false, null, prefer-expression, static, undefined, namespaced), class-*, html-entities-*, nbsp*, pre-tag, preserve-whitespaces, spread-element-*, svg*, textarea*: attr-case-html, attr-nullish-removed, attr-stringified, attr-static, attr-xlink, class-*, charref-*, ws-*, attr-spread-*, ns-*, textarea-*.
- runtime-runes attribute-parts, attribute-if-string, element-is-attribute, empty-class-attribute-template, html-entity-line-feed, inline-expressions, svg-element-attribute-serialize, text-multiple-*: attr-eval-concatenation, attr-avoid-is, element-is-static, class-static-empty, charref-line-feed-attribute, expression-stringify, attr-case-html.

### n/a

- runtime-runes/svg-attribute-case: lowercase spellings that the HTML parser adjusts (viewbox) are implementation-defined (Annex E); the reference gives different results with fragments: 'tree' (reported as a cross-chapter finding).
- runtime-xhtml: XHTML output is not part of this chapter.
- runtime-production samples about code size, css samples, snapshot samples: generated code is not observable behavior.
- runtime-runes option-rich-content, rich-option-component: customizable select with host support is unreachable in the harness DOM (see html.customizable-select.*).
- runtime-browser/hydrate-large-text-node, spread-input-number-incomplete-value, dom-clobbering-cache-symbols-spread: need a real browser (text node splitting, input sanitization); not reproducible in jsdom.

## Mutation gaps (Annex G)

Survivors of `tools/mutation/report.json` in the markup compiler and runtime files were triaged. New tests kill: the entity table (charref-named-table), the supplementary-plane check of ValidateCharacterReference (charref-supplementary-special-plane), autofocus handling (attr-autofocus-falsy, attr-autofocus-spread), the dev placement check across components (placement-ssr-dev-ancestor), bidi checks at the start of a text node (bidi-text-start), the static select default value (select-default-value-static), the script end handling of the template builder (element-script-destroy), server stringification of concatenated values (attr-eval-concatenation-dynamic), the `use_default` branch of spread attributes (attr-spread-input-clear), and srcset splitting during hydration (attr-hydration-srcset). The remaining survivors in `element.js`, `RegularElement` (analysis and client visitors) and `template.js` are equivalent mutants: they change generated code only (for example `importNode` vs `cloneNode` choice, or an order of independent statements) and give the same DOM in every mode.

## Expected failures of wave 2

These tests fail against the reference and are expected failures (`tests/adapters/reference.expected-failures.json`), described in Annex F (`sec-annex-f-void-command`, `sec-annex-f-select-multiple-value`).

- void-command [client], [hydrate]: mounting or hydrating `<div><command><span>{n}</span>...</div>` throws a `TypeError` in `only_child` (reading `firstChild`), because the reference walks the template (whose HTML parser makes the nodes after `<command>` its children) as if they were siblings. Only the absence of a crash and the rendering and update of those nodes are required ([[markup.void.command]]); their DOM position is implementation-defined (Annex E). The server mode passes: the reference outputs `<command>` without an end tag, as the spec requires.
- select-multiple-invalid-number, select-multiple-invalid-prod, select-multiple-invalid-nullish [client], [hydrate]: for a `select` with `multiple`, the reference compiles a `value` attribute to `select.value = select.__value = v` before `select_option(select, v)`. The assignment converts v to a String, which deselects every option for `123`, `null` or `undefined` (static), and for an update to `null` or `undefined`. Evidence that the selection is meant to be kept: the comments of `select_option` ("If value is null or undefined, keep the selection as is", "If not an array, warn and keep the selection as is"), the text and documentation of `select_multiple_invalid_value` ("The selection will be kept as is"), and the binding (bind.select.multiple-nullish, 11-bindings). History: the assignment was introduced by sveltejs/svelte#10848 (commit efe85fcce) and kept by sveltejs/svelte#15326 (commit d8e78f7f5); the checks and the warning were added by sveltejs/svelte#14816 (commit de8094910) for sveltejs/svelte#14815, an issue about a crash, so the warning text was never true for a value that does not match the selected option. The spec now says explicitly that step 6 of ApplyAttribute does not apply to `select` ([[html.select.value]]).
