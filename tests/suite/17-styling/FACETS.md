# Facets: 17-styling

For each requirement of `spec/17-styling`, the facets of completeness and the tests that cover them (directory names under this folder), or `n/a` with a reason.

Facets: **basic** (positive case), **edge** (boundary values and edge inputs), **negative** (error or must-not paths), **modes** (client, server, hydrate; dev; runes and legacy; experimental.async), **interactions** (with other constructs), **dynamic** (updates, removal, re-insertion), **branches** (one test per observable algorithm branch).

Unless restricted by `modes`, every `runtime` test runs in client, server and hydrate mode, so "client/server/hydrate" names one test that runs in all three. Requirements about the style sheet (syntax, early errors, analysis, warnings) are compile-time: their result does not depend on the compilation target or on `dev`, and they are the same in runes and legacy mode, because the style sheet is not affected by the mode. Their runtime consequences are tested through the `scope-*` tests.

The scope that an element bears is observed without asserting the scope class name: a test adds a probe class to the element and checks whether a scoped `.probe` rule of the component then applies (for example `scope-mark-attribute-operators`).

## css.syntax.accept

- basic: syntax-assorted
- edge: syntax-empty-style-element (empty style sheet), syntax-comments-repeated, syntax-comment-apostrophe, syntax-comment-between-selectors, syntax-identifier-argument, analysis-escapes-hex (unicode and escapes), syntax-escape-out-of-range, syntax-escape-out-of-range-runtime (escape above U+10FFFF), syntax-escape-zero, syntax-escape-surrogate (escapes that denote U+FFFD), syntax-at-* (@charset, @font-face, @import, @namespace, @page, nested @page, @supports), syntax-media-queries, syntax-media-query-words, syntax-container-queries, syntax-namespace-prefix, syntax-empty-rule, syntax-unknown-at-rule-in-block
- negative: see the error requirements below
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: syntax-empty-style-element, syntax-selectors-runtime (client/server/hydrate); dev: syntax-empty-rule-dev
- interactions: nested rules: syntax-assorted; at-rules: syntax-at-*
- dynamic: n/a: static property of the source
- branches: top-level separators, at-rules with and without block, rules: syntax-assorted
- cited by: analysis-escapes-hex, syntax-assorted, syntax-at-charset, syntax-at-font-face, syntax-at-import, syntax-at-namespace, syntax-at-page, syntax-at-page-nested, syntax-at-supports, syntax-comment-apostrophe, syntax-comment-between-selectors, syntax-comments-repeated, syntax-container-queries, syntax-empty-rule, syntax-empty-rule-dev, syntax-empty-style-element, syntax-escape-out-of-range, syntax-escape-out-of-range-runtime, syntax-escape-surrogate, syntax-escape-zero, syntax-identifier-argument, syntax-media-queries, syntax-media-query-words, syntax-namespace-prefix, syntax-selectors-runtime, syntax-unknown-at-rule-in-block, unused-list-comment

## css.syntax.cdo-cdc

- basic: syntax-cdo-cdc
- edge: syntax-cdo-cdc-comment (around a comment), syntax-cdo-cdc-runtime (around a rule)
- negative: inside a block: syntax-cdo-in-block
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: syntax-cdo-cdc-runtime
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: top level: syntax-cdo-cdc; block: syntax-cdo-in-block
- cited by: syntax-cdo-cdc, syntax-cdo-cdc-comment, syntax-cdo-cdc-runtime, syntax-cdo-in-block

## css.syntax.lenient-declaration

- basic: syntax-declaration-without-colon
- edge: n/a: single form
- negative: n/a: the requirement is an acceptance
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: syntax-declaration-without-colon

## css.syntax.custom-property-empty

- basic: syntax-custom-property-empty
- edge: syntax-custom-property-values (empty value, !important alone, in :root)
- negative: non-custom empty value: see css.syntax.empty-declaration
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: syntax-custom-property-empty, syntax-custom-property-values

## css.syntax.strings-and-urls

- basic: syntax-strings-and-urls
- edge: syntax-quote-in-string, syntax-special-characters ({;} in selector strings and values), unused-comment-close (*/ in strings), syntax-at-import (url() with //)
- negative: unterminated string: syntax-unexpected-eof-string, error-mismatched-quotes
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: syntax-selectors-runtime
- interactions: attribute selectors: syntax-special-characters
- dynamic: n/a: static property of the source
- branches: string, url(): syntax-strings-and-urls
- cited by: syntax-at-import, syntax-quote-in-string, syntax-selectors-runtime, syntax-special-characters, syntax-strings-and-urls, unused-comment-close

## css.syntax.nested-rules

- basic: syntax-assorted
- edge: syntax-at-page-nested, syntax-unknown-at-rule-in-block, unused-nested-at-rule (rule whose block holds only an at-rule)
- negative: n/a
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: nesting semantics: see css.analysis.nesting, css.nesting.*
- dynamic: n/a: static property of the source
- branches: nested rule, nested at-rule: syntax-assorted
- cited by: scope-at-rules-other, syntax-assorted, syntax-at-page-nested, syntax-unknown-at-rule-in-block, unused-nested-at-rule

## css.syntax.expected-identifier

- basic: syntax-expected-identifier-not-css, error-not-css
- edge: syntax-expected-identifier-digit (digit and -digit), syntax-expected-identifier-after-comma (trailing comma), syntax-expected-identifier-string-argument, syntax-missing-comma, syntax-comment-inside-selector, syntax-cdo-in-block, error-style-content-markup (markup in an unclosed style)
- negative: every case is negative
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: after @: syntax-expected-identifier-at; after #: syntax-expected-identifier-hash; after .: syntax-expected-identifier-digit; after :: syntax-expected-identifier-colon; after ::: syntax-expected-identifier-double-colon; attribute name: syntax-expected-identifier-attribute-name ([=x]), syntax-expected-identifier-attribute-empty ([ ]); compound start: syntax-expected-identifier-not-css, syntax-expected-identifier-string-argument; empty list or trailing comma: syntax-expected-identifier-after-comma
- cited by: error-not-css, error-style-content-markup, syntax-cdo-in-block, syntax-comment-inside-selector, syntax-expected-identifier-after-comma, syntax-expected-identifier-at, syntax-expected-identifier-attribute-empty, syntax-expected-identifier-attribute-name, syntax-expected-identifier-colon, syntax-expected-identifier-digit, syntax-expected-identifier-double-colon, syntax-expected-identifier-hash, syntax-expected-identifier-not-css, syntax-expected-identifier-string-argument, syntax-missing-comma

## css.syntax.trailing-combinator

- basic: syntax-trailing-combinator
- edge: syntax-trailing-combinator-list (before a comma), error-trailing-combinator-rule
- negative: every case is negative; leading combinator: css.selector.leading-combinator
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: before {: syntax-trailing-combinator; before ,: syntax-trailing-combinator-list; before ) of pseudo-class arguments: syntax-trailing-combinator-argument
- cited by: error-trailing-combinator-rule, syntax-trailing-combinator, syntax-trailing-combinator-argument, syntax-trailing-combinator-list

## css.syntax.empty-declaration

- basic: syntax-empty-declaration
- edge: syntax-empty-declaration-comment (comment only), syntax-empty-declaration-end-of-block, error-empty-declaration-forms (color:; before other declarations)
- negative: near miss: syntax-custom-property-empty
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: terminated by ; and by }: the tests listed
- cited by: error-empty-declaration-forms, syntax-empty-declaration, syntax-empty-declaration-comment, syntax-empty-declaration-end-of-block

## css.syntax.expected-token-eof

- basic: syntax-eof-block-item
- edge: syntax-eof-attribute-name, syntax-eof-attribute-flags, syntax-eof-comment-in-value
- negative: every case is negative
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: comment, block, attribute selector: one test each
- cited by: syntax-eof-attribute-flags, syntax-eof-attribute-name, syntax-eof-block-item, syntax-eof-comment-in-value

## css.syntax.unexpected-eof

- basic: syntax-eof-selector
- edge: syntax-unexpected-eof-block, syntax-unexpected-eof-string, syntax-eof-comment-in-string, syntax-eof-attribute-value, error-mismatched-quotes
- negative: every case is negative
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: selector: syntax-eof-selector; value: syntax-unexpected-eof-block; string: syntax-unexpected-eof-string, syntax-eof-comment-in-string; attribute value: syntax-eof-attribute-value; at-rule prelude: syntax-eof-at-rule-prelude; declaration property: syntax-eof-property; immediately after \: syntax-eof-after-backslash; unquoted url: syntax-eof-url
- cited by: error-mismatched-quotes, syntax-eof-after-backslash, syntax-eof-at-rule-prelude, syntax-eof-attribute-value, syntax-eof-comment-in-string, syntax-eof-property, syntax-eof-selector, syntax-eof-url, syntax-unexpected-eof-block, syntax-unexpected-eof-string

## css.syntax.expected-token

- basic: syntax-expected-token-at-rule
- edge: syntax-expected-token-comment, syntax-expected-token-attribute
- negative: every case is negative
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: ; of an at-rule, */ of a comment, ] of an attribute selector: one test each
- cited by: syntax-expected-token-at-rule, syntax-expected-token-attribute, syntax-expected-token-comment

## css.global-block.modifier-start

- basic: global-block-modifier-start, error-global-block-modifier-start-top
- edge: n/a
- negative: near misses: global-block-modifier-descendant-ok, global-block-modifier-start-nested-ok
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: nested in a rule: global-block-modifier-start-nested-ok
- dynamic: n/a: static property of the source
- branches: top-level and first: negative; not first / nested: near misses
- cited by: error-global-block-modifier-start-top, global-block-modifier-descendant-ok, global-block-modifier-start, global-block-modifier-start-nested-ok

## css.global-block.modifier

- basic: global-block-modifier, error-global-block-modifier-after
- edge: global-block-modifier-repeated (.x:global:global)
- negative: near misses: global-block-modifier-descendant-ok, global-block-modifier-repeated-ok
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: first bare :global not first: negative; later :global after a leading one: near miss
- cited by: error-global-block-modifier-after, global-block-modifier, global-block-modifier-descendant-ok, global-block-modifier-repeated, global-block-modifier-repeated-ok

## css.global-block.combinator

- basic: global-block-combinator, error-global-block-combinator-child
- edge: global-block-combinator-sibling (+), error-global-block-combinator-followed
- negative: near miss: global-block-combinator-after-ok
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: >, + : one test each
- cited by: error-global-block-combinator-child, error-global-block-combinator-followed, global-block-combinator, global-block-combinator-after-ok, global-block-combinator-sibling

## css.global-block.list

- basic: global-block-list
- edge: error-global-block-list-lone (lone :global first, then :global .y)
- negative: near miss: global-block-list-all-global-ok
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: error-global-block-list-lone, global-block-list

## css.global-block.list-mixed

- basic: global-block-list-mixed, error-global-block-list-forms
- edge: global-block-list-mixed-order (entry without :global first; expected failure of the reference)
- negative: near miss: global-block-list-all-global-ok
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: both orders: the two tests
- cited by: error-global-block-list-forms, global-block-list-all-global-ok, global-block-list-mixed, global-block-list-mixed-order

## css.global-block.declaration

- basic: global-block-declaration
- edge: global-block-declaration-nested, error-global-block-declaration-forms
- negative: near miss: global-block-declaration-prefixed-ok
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: lone global block: negative; prefixed: near miss
- cited by: error-global-block-declaration-forms, global-block-declaration, global-block-declaration-nested, global-block-declaration-prefixed-ok

## css.global-block.nested-modifier-start

- basic: global-block-nested-modifier-start, error-global-block-nesting-lone
- edge: n/a
- negative: near misses: global-block-nested-nesting-ok, error-global-block-nesting-lone (its accepted prefix)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: lone top-level block: negative; prefixed block, block nested in a rule: near misses
- cited by: error-global-block-nesting-lone, global-block-nested-modifier-start, global-block-nested-nesting-ok

## css.global-block.placement

- basic: global-block-placement, error-global-block-in-is
- edge: global-block-placement-has (:has(a :global))
- negative: near miss: global-block-placement-function-ok
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: :is, :has: one test each
- cited by: error-global-block-in-is, global-block-placement, global-block-placement-function-ok, global-block-placement-has

## css.global.placement

- basic: global-placement, error-global-middle
- edge: global-placement-pseudo, error-global-middle-pseudo, error-global-middle-pseudo-element
- negative: near misses: global-placement-ok, global-placement-last-with-pseudo-ok (:global(...) followed by a pseudo-element or pseudo-class in the last relative selector)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: middle with and without pseudo-class/pseudo-element: tests listed
- cited by: error-global-middle, error-global-middle-pseudo, error-global-middle-pseudo-element, global-placement, global-placement-last-with-pseudo-ok, global-placement-ok, global-placement-pseudo

## css.global.selector-list

- basic: global-selector-list, error-global-type-not-first
- edge: global-selector-list-second, error-global-type-compound-not-first, error-global-type-after-pseudo-element; global-selector-list-universal (.foo:global(*)), global-selector-list-universal-compound (.foo:global(*.a))
- negative: near misses: global-selector-list-ok, error-global-type-not-first-after-ok (its accepted prefix), global-selector-list-after-pseudo-element-ok (class, attribute and pseudo-class arguments after a pseudo-element)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: after class, after pseudo-element: tests listed; type selector, universal selector: global-selector-list, global-selector-list-universal
- cited by: error-global-type-after-pseudo-element, error-global-type-compound-not-first, error-global-type-not-first, error-global-type-not-first-after-ok, global-selector-list, global-selector-list-after-pseudo-element-ok, global-selector-list-ok, global-selector-list-second, global-selector-list-universal, global-selector-list-universal-compound

## css.global.type-after

- basic: global-type-after
- edge: global-universal-after (*), error-type-after-global-forms
- negative: near misses: global-type-after-class-ok (class), global-type-after-forms-ok (pseudo-class, pseudo-element, id, attribute)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: type, universal: one test each
- cited by: error-type-after-global-forms, global-type-after, global-type-after-class-ok, global-type-after-forms-ok, global-universal-after

## css.global.selector

- basic: global-selector, error-global-list-descendant
- edge: global-selector-compound, error-global-list-nested-is, error-global-list-attribute, error-global-list-escaped-paren (commas that are not list separators), error-global-list-before-descendant, error-global-list-pseudo-element
- negative: near misses: global-selector-standalone-ok, global-selector-list-near-miss (a :global list as a whole complex selector of a list; commas inside :is in the argument after a combinator)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: more than one relative selector, more than one simple selector: tests listed
- cited by: error-global-list-attribute, error-global-list-before-descendant, error-global-list-descendant, error-global-list-escaped-paren, error-global-list-nested-is, error-global-list-pseudo-element, global-selector, global-selector-compound, global-selector-list-near-miss, global-selector-standalone-ok

## css.nesting.placement

- basic: nesting-placement
- edge: nesting-placement-global-list, nesting-placement-global-not-first, error-nesting-in-global-not-first, nesting-placement-pseudo-class-argument (p:is(&))
- negative: nesting-placement-media (top-level @media), nesting-placement-pseudo-class-argument; near miss: nesting-placement-ok, nesting-placement-pseudo-element-argument-ok (p::slotted(&) is not examined)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: at-rules: nesting-placement-media
- dynamic: n/a: static property of the source
- branches: plain, in :global(...) first and not first, in pseudo-class arguments (error), in pseudo-element arguments (accepted): tests listed
- cited by: error-nesting-in-global-not-first, nesting-placement, nesting-placement-global-list, nesting-placement-global-not-first, nesting-placement-media, nesting-placement-ok, nesting-placement-pseudo-class-argument, nesting-placement-pseudo-element-argument-ok

## css.selector.leading-combinator

- basic: leading-combinator
- edge: error-leading-combinator-sibling (+), error-leading-combinator-after-ok
- negative: leading-combinator-media, error-leading-combinator-in-media; near miss: leading-combinator-nested-ok, leading-combinator-pseudo-class-argument-ok (p:has(> a)), leading-combinator-pseudo-element-argument-ok (p::slotted(> a) is not examined)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: at-rules: leading-combinator-media
- dynamic: n/a: static property of the source
- branches: top level, in at-rule, nested, pseudo-class arguments, pseudo-element arguments: tests listed
- cited by: error-leading-combinator-after-ok, error-leading-combinator-in-media, error-leading-combinator-sibling, leading-combinator, leading-combinator-media, leading-combinator-nested-ok, leading-combinator-pseudo-class-argument-ok, leading-combinator-pseudo-element-argument-ok

## css.analysis.child-component

- basic: analysis-child-component
- edge: n/a
- negative: scope-child-component (child elements are not styled)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-child-component, scope-attribute-space
- interactions: component children: analysis-descendant-through-component
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: analysis-child-component, scope-child-component

## css.analysis.html-tag

- basic: analysis-html-tag
- edge: n/a
- negative: scope-html-tag
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-html-tag, scope-global-inner
- interactions: :global(...) after an element with {@html}: scope-global-inner
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: analysis-html-tag, scope-global-inner, scope-html-tag

## css.analysis.svelte-head

- basic: analysis-svelte-head
- edge: universal selector: analysis-svelte-head-runtime
- negative: analysis-svelte-head-runtime (head elements not scoped)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime client/server/hydrate: analysis-svelte-head-runtime
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: analysis-svelte-head, analysis-svelte-head-runtime

## css.analysis.snippet

- basic: analysis-snippet-unrendered
- edge: analysis-snippet-exported (snippet exported from the module script), analysis-recursive-snippets, analysis-recursive-snippets-loop
- negative: analysis-render-site-prop-callee, analysis-render-site-component-attributes (no render site)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: render tags, components, props: analysis-render-site-*, analysis-snippet-cases, analysis-has-render-tag
- dynamic: n/a: static property of the source
- branches: render-site kinds: analysis-render-site-component-attributes, -bind, -snippet-prop, -spread, -dynamic-callee, -prop-callee
- cited by: analysis-descendant-through-snippet, analysis-has-render-tag, analysis-render-site-component-attributes, analysis-render-site-component-bind, analysis-render-site-component-snippet-prop, analysis-render-site-component-spread, analysis-render-site-dynamic-callee, analysis-render-site-prop-callee, analysis-snippet-cases, analysis-snippet-descendant, analysis-snippet-exported, analysis-snippet-unrendered

## css.analysis.type

- basic: analysis-type-mismatch
- edge: analysis-type-case-insensitive, syntax-namespace-prefix (namespace prefix ignored), analysis-svelte-element-tag
- negative: analysis-type-mismatch
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-svelte-element-runtime, scope-svg, scope-assorted-selectors
- interactions: svelte:element: analysis-type-svelte-element, analysis-sibling-svelte-element
- dynamic: scope-svelte-element-runtime (tag changes)
- branches: name, *, svelte:element: tests listed
- cited by: analysis-sibling-svelte-element, analysis-svelte-element-class, analysis-svelte-element-tag, analysis-type-case-insensitive, analysis-type-mismatch, analysis-type-svelte-element, scope-assorted-selectors, scope-svelte-element-runtime, scope-svg, syntax-namespace-prefix

## css.analysis.class-static

- basic: analysis-class-static
- edge: analysis-class-empty (class=""), analysis-attribute-word-whitespace (line breaks), analysis-prune-edge-cases (substrings), analysis-identifier-escapes
- negative: analysis-class-static, scope-mark-class-id (not scoped)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-mark-class-id, scope-custom-element
- interactions: svelte:element: analysis-class-svelte-element, analysis-svelte-element-class
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: analysis-attribute-word-whitespace, analysis-class-empty, analysis-class-static, analysis-class-svelte-element, analysis-identifier-escapes, analysis-prune-edge-cases, analysis-svelte-element-class, scope-custom-element, scope-mark-class-id

## css.analysis.escapes

- basic: analysis-identifier-escapes
- edge: analysis-escapes-hex (hex escapes with optional white space, line breaks), analysis-attribute-name-escape and analysis-attribute-name-escape-runtime (expected failures of the reference), syntax-escape-zero, syntax-escape-zero-compile (escape of zero denotes U+FFFD), syntax-escape-surrogate, syntax-escape-surrogate-compile (escape of a surrogate), syntax-escape-out-of-range-runtime (escape above U+10FFFF); the zero, surrogate and out-of-range tests are expected failures of the reference (see the NOTE in sec-style-sheet-syntax-identifiers)
- negative: analysis-escapes-hex (\61  sdf with two spaces is unused)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: analysis-escapes-runtime, analysis-attribute-name-escape-runtime, syntax-escape-zero, syntax-escape-surrogate, syntax-escape-out-of-range-runtime (client/server/hydrate)
- interactions: class: directive names: analysis-identifier-escapes-class-directive
- dynamic: analysis-escapes-runtime (a class with an escaped character added by a class: directive)
- branches: type, class, id, attribute names: tests listed; non-hexadecimal escape, hexadecimal escape with and without trailing white space, U+FFFD for zero, surrogate and out of range: tests listed
- cited by: analysis-attribute-name-escape, analysis-attribute-name-escape-runtime, analysis-escapes-hex, analysis-escapes-runtime, analysis-identifier-escapes, analysis-identifier-escapes-class-directive, analysis-prune-edge-cases, syntax-escape-out-of-range-runtime, syntax-escape-surrogate, syntax-escape-surrogate-compile, syntax-escape-zero, syntax-escape-zero-compile

## css.analysis.class-dynamic

- basic: analysis-class-dynamic
- edge: analysis-class-dynamic-concat, analysis-class-concat-ternary, analysis-class-ternary, analysis-class-ternary-concat, analysis-class-ternary-nested, analysis-class-unknown, analysis-class-ternary-unknown; 20/21 boundary of the bail-out: analysis-class-dynamic-limit-20 (known), analysis-class-dynamic-limit-21 (unknown); scope-class-dynamic-concat-server
- negative: analysis-class-ternary (.maybeactive unused)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-mark-class-id, scope-mark-unknown-ancestors, scope-async
- interactions: object/array: see css.analysis.class-object-array
- dynamic: scope-mark-class-id (class added later on a scoped element)
- branches: Gather step 1 (literal) and 2 (conditional): analysis-class-dynamic, analysis-class-ternary*; step 3 (a && b) outside an array with an unknown left operand ('', 'false', 'NaN', '0' possible): analysis-class-and-unknown; with a known left operand: analysis-class-and-known; inside an array (falsy values dropped): see css.analysis.class-object-array; step 4 (a || b, a ?? b) with known operands: analysis-class-logical-or; with an unknown operand: analysis-class-logical-unknown; step 7 (unknown): analysis-class-unknown; PossibleAttributeValues more than 20 values on the non-combining path (step 2.e): analysis-class-dynamic-limit-21, with exactly 20: analysis-class-dynamic-limit-20; the combining path (step 2.b.ii) does not bail out (32 concatenated combinations, a 21-way chunk after text): analysis-class-dynamic-limit-concat
- cited by: analysis-class-and-known, analysis-class-and-unknown, analysis-class-array-unknown, analysis-class-concat-ternary, analysis-class-dynamic, analysis-class-dynamic-concat, analysis-class-dynamic-limit-20, analysis-class-dynamic-limit-21, analysis-class-dynamic-limit-concat, analysis-class-logical-or, analysis-class-logical-unknown, analysis-class-object-computed-unknown, analysis-class-object-spread-unknown, analysis-class-ternary, analysis-class-ternary-concat, analysis-class-ternary-nested, analysis-class-ternary-unknown, analysis-class-unknown, scope-async, scope-class-dynamic-concat-server, scope-global-inner, scope-mark-class-id, scope-mark-unknown-ancestors, scope-svelte-element-class-directive

## css.analysis.class-directive

- basic: analysis-class-directive
- edge: analysis-class-directive-cases (directive without class attribute), analysis-identifier-escapes-class-directive
- negative: analysis-class-directive-cases (.forth unused), scope-svelte-element-class-directive (class: directive with another name does not scope)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-svelte-element-class-directive, scope-legacy
- interactions: svelte:element: scope-svelte-element-class-directive
- dynamic: scope-svelte-element-class-directive
- branches: directive with the class name, with another name: tests listed
- cited by: analysis-attribute-class-style-directive, analysis-class-directive, analysis-class-directive-cases, analysis-identifier-escapes-class-directive, scope-legacy, scope-svelte-element-class-directive

## css.analysis.class-object-array

- basic: analysis-class-object-array
- edge: analysis-class-object-array-prune (nested arrays, quoted keys with spaces, shorthand properties, && in arrays)
- negative: analysis-class-object-array-prune (.unused); unknown: analysis-class-array-unknown, analysis-class-object-spread-unknown, analysis-class-object-computed-unknown
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: analysis-class-object-array-runtime
- interactions: n/a
- dynamic: analysis-class-object-array-runtime (an object key and an array element become classes at runtime; the rules are kept and apply)
- branches: array, object, spread property, computed key: tests listed
- cited by: analysis-class-array-unknown, analysis-class-object-array, analysis-class-object-array-prune, analysis-class-object-array-runtime, analysis-class-object-computed-unknown, analysis-class-object-spread-unknown

## css.analysis.spread

- basic: analysis-spread
- edge: analysis-sibling-spread; scope-spread-static-class (spread before and after a static class)
- negative: n/a: a spread always might match
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-spread-runtime
- interactions: sibling combinators: analysis-sibling-spread
- dynamic: scope-spread-runtime (spread object replaced)
- branches: single branch
- cited by: analysis-sibling-spread, analysis-spread, scope-spread-runtime, scope-spread-static-class

## css.analysis.id

- basic: analysis-id
- edge: n/a
- negative: scope-mark-class-id (other id not scoped)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-mark-class-id
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: analysis-id, scope-mark-class-id

## css.analysis.attribute

- basic: analysis-attribute-operators
- edge: analysis-attribute-boolean, analysis-attribute-name-only, analysis-attribute-unquoted, analysis-attribute-empty-value, analysis-attribute-word-whitespace, analysis-attribute-ts-as, analysis-attribute-quote-in-value and analysis-attribute-quote-in-value-runtime (expected failures of the reference), analysis-attribute-name-escape and analysis-attribute-name-escape-runtime (expected failures)
- negative: analysis-attribute-operators, scope-mark-attribute-operators (non-matching elements not scoped)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-mark-attribute-operators, scope-attribute-space, analysis-attribute-quote-in-value-runtime, analysis-attribute-name-escape-runtime
- interactions: spread, directives: see css.analysis.spread, css.analysis.attribute-directives
- dynamic: n/a: static property of the source
- branches: =, ~=, |=, ^=, $=, *=, no value: scope-mark-attribute-operators
- cited by: analysis-attribute-boolean, analysis-attribute-empty-value, analysis-attribute-name-escape, analysis-attribute-name-escape-runtime, analysis-attribute-name-only, analysis-attribute-operators, analysis-attribute-quote-in-value, analysis-attribute-quote-in-value-runtime, analysis-attribute-ts-as, analysis-attribute-unquoted, analysis-attribute-word-whitespace, analysis-prune-edge-cases, scope-attribute-space, scope-mark-attribute-operators, syntax-special-characters

## css.analysis.attribute-case

- basic: analysis-attribute-case
- edge: analysis-attribute-case-flags (s and i), analysis-attribute-html-case (method, type)
- negative: analysis-attribute-case-flags (s flag unused)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-mark-attribute-operators (i flag)
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: i flag, s flag, case-insensitive HTML attribute, other attribute: tests listed
- cited by: analysis-attribute-case, analysis-attribute-case-flags, analysis-attribute-html-case, scope-mark-attribute-operators

## css.analysis.attribute-open

- basic: analysis-attribute-open
- edge: analysis-attribute-open-details, analysis-attribute-open-dialog; analysis-attribute-open-case ([OPEN], [Open], DETAILS[OPEN]: ASCII case-insensitive)
- negative: n/a: no negative branch
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: analysis-attribute-open-runtime, analysis-attribute-directives-runtime (bind:open)
- interactions: bind:open: analysis-attribute-bind
- dynamic: analysis-attribute-open-runtime (the open attribute is added at runtime and the kept rule applies), analysis-attribute-directives-runtime (bind:open)
- branches: details, dialog: one test each; name in another letter case: analysis-attribute-open-case
- cited by: analysis-attribute-directives-runtime, analysis-attribute-open, analysis-attribute-open-case, analysis-attribute-open-details, analysis-attribute-open-dialog, analysis-attribute-open-runtime

## css.analysis.attribute-directives

- basic: analysis-attribute-directives
- edge: analysis-attribute-bind, analysis-attribute-class-style-directive
- negative: n/a
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: analysis-attribute-directives-runtime
- interactions: n/a
- dynamic: analysis-attribute-directives-runtime (the attribute appears at runtime through bind:open, style: and a value attribute on a bound input; the kept rules apply)
- branches: bind:, style:, class: (for [class]): tests listed
- cited by: analysis-attribute-bind, analysis-attribute-class-style-directive, analysis-attribute-directives, analysis-attribute-directives-runtime

## css.analysis.pseudo

- basic: analysis-pseudo
- edge: scope-assorted-selectors (pseudo-element, :first-child); unused-pseudo-element-argument
- negative: n/a: pseudo-classes never prevent a match
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-assorted-selectors
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: pseudo-class, pseudo-element: analysis-pseudo
- cited by: analysis-pseudo, unused-pseudo-element-argument

## css.analysis.descendant

- basic: analysis-descendant-missing
- edge: analysis-descendant-unmatched, analysis-child-combinator-unused, analysis-prune-edge-cases (deep chains), analysis-global-child-combinator, analysis-global-child-combinator-chain, analysis-selectedcontent, analysis-selectedcontent-cases, analysis-recursive-snippets-loop
- negative: analysis-descendant-missing, analysis-selectedcontent-unused
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-mark-combinators, scope-descendant-requires-scope
- interactions: components: analysis-descendant-through-component; snippets: analysis-descendant-through-snippet, analysis-snippet-cases; svelte:element: analysis-svelte-element-tag
- dynamic: n/a: static property of the source
- branches: descendant, child, through component, through snippet render sites: tests listed
- cited by: analysis-child-combinator-unused, analysis-descendant-missing, analysis-descendant-through-component, analysis-descendant-through-snippet, analysis-descendant-unmatched, analysis-global-child-combinator, analysis-global-child-combinator-chain, analysis-prune-edge-cases, analysis-recursive-snippets, analysis-recursive-snippets-loop, analysis-render-site-component-attributes, analysis-render-site-component-bind, analysis-render-site-component-snippet-prop, analysis-render-site-component-spread, analysis-render-site-dynamic-callee, analysis-render-site-prop-callee, analysis-selectedcontent, analysis-selectedcontent-cases, analysis-selectedcontent-unused, analysis-snippet-cases, analysis-snippet-descendant, analysis-svelte-element-tag, scope-assorted-selectors, scope-mark-combinators

## css.analysis.sibling

- basic: analysis-sibling-adjacent, analysis-sibling-general
- edge: analysis-sibling-*-universal, analysis-sibling-*-each-boundary (wrap-around), analysis-sibling-*-each-nested, analysis-recursive-snippets
- negative: analysis-sibling-adjacent-if, analysis-sibling-general-if (exhaustive branches are not siblings)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-sibling, analysis-sibling-svelte-component-runtime; legacy slots: analysis-sibling-*-slot-*, analysis-sibling-*-nested-slots*
- interactions: if: analysis-sibling-*-if*; each: -each*; await: -await*; key: -key; render tags: -render-tag, analysis-sibling-render-tag-global; components: analysis-sibling-adjacent-component*; slots: -slot*; svelte:element: analysis-sibling-svelte-element; svelte:component: analysis-sibling-svelte-component and analysis-sibling-svelte-component-runtime (expected failures of the reference); spread: analysis-sibling-spread; column combinator: analysis-column-combinator
- dynamic: scope-sibling (block content appears)
- branches: + and ~ through every block kind, exhaustive and not: tests listed
- cited by: analysis-column-combinator, analysis-recursive-snippets, analysis-recursive-snippets-loop, analysis-sibling-adjacent, analysis-sibling-adjacent-await, analysis-sibling-adjacent-await-not-exhaustive, analysis-sibling-adjacent-component, analysis-sibling-adjacent-component-children, analysis-sibling-adjacent-component-snippet, analysis-sibling-adjacent-each, analysis-sibling-adjacent-each-boundary, analysis-sibling-adjacent-each-else, analysis-sibling-adjacent-each-else-nested, analysis-sibling-adjacent-each-nested, analysis-sibling-adjacent-global, analysis-sibling-adjacent-if, analysis-sibling-adjacent-if-each, analysis-sibling-adjacent-if-not-exhaustive, analysis-sibling-adjacent-key, analysis-sibling-adjacent-nested-slots, analysis-sibling-adjacent-nested-slots-flattened, analysis-sibling-adjacent-render-tag, analysis-sibling-adjacent-slot-attribute, analysis-sibling-adjacent-slot-fallback-after, analysis-sibling-adjacent-slot-fallback-before, analysis-sibling-adjacent-slot-fallback-missing, analysis-sibling-adjacent-slot-named-between, analysis-sibling-adjacent-slots-between, analysis-sibling-adjacent-universal, analysis-sibling-each, analysis-sibling-general, analysis-sibling-general-await, analysis-sibling-general-await-not-exhaustive, analysis-sibling-general-each, analysis-sibling-general-each-boundary, analysis-sibling-general-each-else, analysis-sibling-general-each-else-nested, analysis-sibling-general-each-nested, analysis-sibling-general-if, analysis-sibling-general-if-each, analysis-sibling-general-if-not-exhaustive, analysis-sibling-general-key, analysis-sibling-general-nested-slots, analysis-sibling-general-nested-slots-flattened, analysis-sibling-general-render-tag, analysis-sibling-general-slot-attribute, analysis-sibling-general-slot-fallback-after, analysis-sibling-general-slot-fallback-before, analysis-sibling-general-slots-between, analysis-sibling-general-universal, analysis-sibling-if, analysis-sibling-render-tag, analysis-sibling-render-tag-global, analysis-sibling-slot-global, analysis-sibling-spread, analysis-sibling-svelte-component, analysis-sibling-svelte-component-runtime, analysis-sibling-svelte-element, scope-sibling

## css.analysis.has

- basic: analysis-has
- edge: analysis-has-cases (child, sibling and nested-block arguments, lists, globals), analysis-has-root, analysis-recursive-snippets
- negative: analysis-has-cases (17 unused)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-pseudo-has
- interactions: render tags: analysis-has-render-tag; nesting: analysis-nesting-in-has; :root: analysis-root-cases
- dynamic: scope-pseudo-has (class added)
- branches: descendant argument, relative argument, global context: analysis-has-cases
- cited by: analysis-has, analysis-has-cases, analysis-has-render-tag, analysis-has-root, analysis-nesting-in-has, analysis-prune-edge-cases, analysis-recursive-snippets, analysis-recursive-snippets-loop, analysis-root-cases, analysis-selectedcontent-cases, scope-pseudo-has

## css.analysis.is-where

- basic: analysis-is-where
- edge: analysis-is-complex, analysis-is-cases, analysis-global-is (only global arguments)
- negative: analysis-is-cases (x :is(.unused))
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: analysis-is-where-runtime
- interactions: n/a
- dynamic: analysis-is-where-runtime (a svelte:element changes from div to section; the rule applies through both arguments)
- branches: local argument, global argument, complex argument: analysis-is-cases
- cited by: analysis-global-is, analysis-is-cases, analysis-is-complex, analysis-is-where, analysis-is-where-runtime

## css.analysis.not

- basic: analysis-not
- edge: analysis-not-cases, analysis-not-global
- negative: n/a: :not never prevents a match
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-pseudo-not
- interactions: :global: analysis-not-global
- dynamic: n/a: static property of the source
- branches: simple argument, complex argument: analysis-not-cases
- cited by: analysis-not, analysis-not-cases, analysis-not-global, scope-pseudo-not

## css.analysis.nesting

- basic: analysis-nesting
- edge: analysis-nesting-explicit, analysis-nesting-cases (&&, & &, .container &), analysis-nesting-combinator, analysis-nesting-in-has, analysis-nesting-global-compound, analysis-global-local-nested
- negative: analysis-nesting-cases (unused nested rules)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: selectedcontent: analysis-selectedcontent-cases
- dynamic: n/a: static property of the source
- branches: implicit and explicit &: tests listed
- cited by: analysis-global-local-nested, analysis-nesting, analysis-nesting-cases, analysis-nesting-combinator, analysis-nesting-explicit, analysis-nesting-global-compound, analysis-nesting-in-has, analysis-selectedcontent-cases

## css.analysis.nesting-global-parent

- basic: analysis-nesting-global-parent
- edge: analysis-nesting-global-compound
- negative: analysis-nesting-global-parent-scoped-pseudo
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: nesting-global-parent-runtime
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: & with and without following scoped pseudo-class: tests listed
- cited by: analysis-nesting-global-compound, analysis-nesting-global-parent, analysis-nesting-global-parent-scoped-pseudo, nesting-global-parent-runtime

## css.scope.mark

- basic: scope-mark
- edge: scope-class-nullish, scope-class-value-changes, scope-svelte-element-class-directive
- negative: scope-mark-class-id, scope-mark-attribute-operators, scope-mark-combinators (elements that cannot match are not scoped)
- modes: client/hydrate: every runtime test; server: scope-mark, scope-mark-class-id, scope-class-value-changes, scope-svelte-element-class-directive; server mode asserts too: the tests compile with css: "injected" and testServer applies the style sheet of the server head to the server body (_lib/css.js withServerStyles), because hydration repairs class mismatches and so cannot stand in for it; dev: scope-dev; legacy: scope-legacy
- interactions: svelte:element: scope-svelte-element-class-directive; :global compounds: global-fn-compound-added-later
- dynamic: scope-mark (classes added later), scope-class-value-changes
- branches: scoped, not scoped: scope-mark
- cited by: global-fn-compound-added-later, scope-class-nullish, scope-class-value-changes, scope-mark, scope-mark-attribute-operators, scope-mark-class-id, scope-mark-combinators, scope-mark-unknown-ancestors, scope-svelte-element-class-directive

## css.scope.mark-stable

- basic: scope-mark-stable
- edge: scope-class-value-changes (null, undefined, numbers, objects); scope-spread-static-class (spread before and after a static class)
- negative: n/a
- modes: client/hydrate; server (initial markup of class={expr}, spread, class: directive): scope-mark-stable, scope-spread-runtime, scope-spread-static-class, scope-svelte-element-class-directive, scope-class-value-changes; server mode asserts too: the tests compile with css: "injected" and testServer applies the style sheet of the server head to the server body (_lib/css.js withServerStyles), because hydration repairs class mismatches and so cannot stand in for it; dev: scope-dev; legacy: scope-legacy, scope-spread-static-class
- interactions: spread: scope-spread-runtime; class: directive: scope-svelte-element-class-directive
- dynamic: scope-mark-stable, scope-class-value-changes, scope-spread-runtime
- branches: class attribute, spread, class: directive: tests listed
- cited by: scope-class-value-changes, scope-dev, scope-legacy, scope-mark-stable, scope-spread-runtime, scope-svelte-element-class-directive

## css.unused.warning

- basic: unused-basic
- edge: unused-class, unused-nested-at-rule, syntax-empty-rule (empty used rule not reported); unused-pseudo-element-argument (p::slotted(.unused) and p::part(...): arguments of pseudo-elements are not visited, no warning)
- negative: used-basic (not reported)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); dev: syntax-empty-rule-dev; legacy: unused-ignore-legacy
- interactions: every analysis test with css_unused_selector
- dynamic: n/a: static property of the source
- branches: used, unused: unused-basic, used-basic
- cited by: analysis-attribute-case-flags, analysis-attribute-empty-value, analysis-attribute-ts-as, analysis-child-combinator-unused, analysis-child-component, analysis-class-concat-ternary, analysis-class-directive-cases, analysis-class-empty, analysis-class-object-array-prune, analysis-class-ternary, analysis-class-ternary-concat, analysis-class-ternary-nested, analysis-descendant-unmatched, analysis-escapes-hex, analysis-global-block-cases, analysis-global-block-nested-cases, analysis-has-cases, analysis-has-render-tag, analysis-host, analysis-is-cases, analysis-nesting-cases, analysis-nesting-combinator, analysis-nesting-in-has, analysis-not-cases, analysis-prune-edge-cases, analysis-root-cases, analysis-sibling-adjacent, analysis-sibling-adjacent-await, analysis-sibling-adjacent-component, analysis-sibling-adjacent-each-boundary, analysis-sibling-adjacent-each-else, analysis-sibling-adjacent-each-else-nested, analysis-sibling-adjacent-each-nested, analysis-sibling-adjacent-global, analysis-sibling-adjacent-if, analysis-sibling-adjacent-if-each, analysis-sibling-adjacent-if-not-exhaustive, analysis-sibling-adjacent-key, analysis-sibling-adjacent-slot-attribute, analysis-sibling-adjacent-universal, analysis-sibling-general, analysis-sibling-general-await, analysis-sibling-general-each-else, analysis-sibling-general-each-else-nested, analysis-sibling-general-if, analysis-sibling-general-if-each, analysis-sibling-general-if-not-exhaustive, analysis-sibling-general-slot-attribute, analysis-sibling-general-universal, analysis-sibling-render-tag-global, analysis-sibling-slot-global, analysis-sibling-svelte-element, analysis-snippet-cases, analysis-svelte-element-class, syntax-empty-rule, syntax-empty-rule-dev, syntax-escape-surrogate-compile, syntax-escape-zero-compile, unused-basic, unused-class, unused-comment-close, unused-global-with-local-descendant, unused-ignore-comment-between, unused-ignore-dashed-runes, unused-ignore-expression-between, unused-ignore-not-adjacent, unused-ignore-other-code, unused-ignore-text-between, unused-list-between, unused-list-comment, unused-list-leading, unused-list-multiple, unused-list-trailing, unused-nested-at-rule, unused-pseudo-element-argument, used-basic

## css.unused.global

- basic: unused-global
- edge: analysis-global-like, analysis-view-transition, analysis-global-is, analysis-not-global, analysis-global-local-nested
- negative: unused-global-with-local, unused-global-with-local-descendant
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: sibling combinators: analysis-sibling-adjacent-global
- dynamic: n/a: static property of the source
- branches: global, global with local part: tests listed
- cited by: analysis-global-is, analysis-global-like, analysis-global-local-nested, analysis-not-global, analysis-sibling-adjacent-global, analysis-view-transition, global-fn-forms, unused-global, unused-global-with-local, unused-global-with-local-descendant

## css.unused.list-entry

- basic: unused-list-entry
- edge: unused-list-leading, unused-list-trailing, unused-list-between, unused-list-multiple, unused-list-comment, unused-comment-close
- negative: n/a
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: injected style sheet: injected-unused-selectors
- dynamic: n/a: static property of the source
- branches: first, middle, last entry: tests listed
- cited by: unused-comment-close, unused-list-between, unused-list-comment, unused-list-entry, unused-list-leading, unused-list-multiple, unused-list-trailing

## css.unused.in-is

- basic: analysis-is-where
- edge: analysis-is-cases
- negative: analysis-is-cases (containing selector unused: the argument is not reported separately)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: analysis-is-cases, analysis-is-where

## css.unused.ignore

- basic: unused-ignore
- edge: unused-ignore-several-codes (several codes, blank lines)
- negative: unused-ignore-css-comment, unused-ignore-not-adjacent (element between), unused-ignore-comment-between (another HTML comment between), unused-ignore-text-between (text between), unused-ignore-expression-between (expression tag between), unused-ignore-other-code
- modes: compile-time: the result does not depend on the target or dev; legacy: unused-ignore-legacy, unused-ignore-dashed-legacy; runes: unused-ignore-dashed-runes
- interactions: legacy dashed codes of svelte-ignore (sec-svelte-ignore): unused-ignore-dashed-legacy (suppresses), unused-ignore-dashed-runes (legacy_code, does not suppress)
- dynamic: n/a: static property of the source
- branches: comment before style, not adjacent, other code, CSS comment: tests listed
- cited by: unused-ignore, unused-ignore-comment-between, unused-ignore-css-comment, unused-ignore-dashed-legacy, unused-ignore-dashed-runes, unused-ignore-expression-between, unused-ignore-legacy, unused-ignore-not-adjacent, unused-ignore-other-code, unused-ignore-several-codes, unused-ignore-text-between

## css.scope.unused

- basic: scope-unused-removed
- edge: injected-unused-selectors (unused entries of lists)
- negative: scope-unused-removed
- modes: client/server/hydrate
- interactions: injected: injected-unused-selectors
- dynamic: scope-unused-removed (class added later)
- branches: single branch
- cited by: injected-unused-selectors, scope-unused-removed

## css.scope.at-rules

- basic: scope-at-rules
- edge: scope-at-rules-container; scope-at-rules-nested (@media nested in a style rule: declarations directly in it, nested rules reached through it, & inside it)
- negative: scope-at-rules (child component not matched); scope-at-rules-container (the unused .missing rule in @container matches nothing, not even the component's own scoped element after it gets the class missing); scope-at-rules-nested (span outside the parent div, and a span of a child component inside it, are not matched)
- modes: client/server/hydrate (scope-at-rules-nested asserts in server mode with withServerStyles)
- interactions: syntax: syntax-media-queries, syntax-container-queries, syntax-at-supports
- dynamic: n/a: static property of the source
- branches: @media, @supports, @layer, @container: scope-at-rules, scope-at-rules-container; at-rule nested in a style rule: scope-at-rules-nested
- cited by: scope-at-rules, scope-at-rules-container, scope-at-rules-nested, scope-at-rules-other, syntax-at-supports, syntax-container-queries, syntax-media-queries, syntax-media-query-words

## css.scope.at-rules-other

- basic: scope-at-rules-other
- edge: scope-at-rules-kept (@font-face, @page, @property, @counter-style)
- edge: empty @layer block in a rule: layer-declared-by-empty-block (reference defect)
- negative: at-rule in the block of a removed rule: unused-rule-layer
- negative: scope-at-rules-other (child component not matched inside @starting-style)
- modes: client/server/hydrate
- interactions: unknown at-rule inside a rule, @layer order: scope-at-rules-other
- dynamic: n/a: static property of the source
- branches: rules inside, declarations inside, at-rule in a rule: tests listed
- cited by: scope-at-rules-kept, scope-at-rules-other

## css.scope.only-own-elements

- basic: scope-child-component
- edge: scope-html-tag, scope-parent-component, scope-pseudo-not, scope-attribute-space
- negative: every test listed is negative
- modes: client/server/hydrate; dev: scope-dev; legacy: scope-legacy
- interactions: component children: scope-blocks-dynamic (the wrapper element of the child is not styled); children, snippet props and legacy slots rendered by a child component that has its own style sheet: scope-children-not-styled-by-child
- dynamic: scope-blocks-dynamic
- branches: child, parent, {@html}: tests listed
- cited by: scope-attribute-space, scope-blocks-dynamic, scope-child-component, scope-children-not-styled-by-child, scope-dev, scope-html-tag, scope-legacy, scope-parent-component, scope-pseudo-not

## css.scope.own-elements

- basic: scope-own-elements
- edge: scope-class-nullish, scope-svg, scope-custom-element, scope-select-option, scope-assorted-selectors; scope-class-dynamic-concat-server (class="{expr} baz" in server output)
- negative: n/a
- modes: client/hydrate; server: scope-own-elements, scope-select-option, scope-svelte-element-runtime, scope-class-dynamic-concat-server, scope-at-rules-nested; server mode asserts too: the tests compile with css: "injected" and testServer applies the style sheet of the server head to the server body (_lib/css.js withServerStyles), because hydration repairs class mismatches and so cannot stand in for it; dev: scope-dev; legacy: scope-legacy, injected-dev-legacy, scope-spread-static-class; experimental.async: scope-async
- interactions: if/each/key/snippet/boundary/svelte:element/component children: scope-blocks-dynamic; instances: scope-instances; svelte:element: scope-svelte-element-runtime
- dynamic: scope-blocks-dynamic (created by updates, re-inserted), scope-async
- branches: single branch
- cited by: global-fn-forms, scope-assorted-selectors, scope-async, scope-blocks-dynamic, scope-children-not-styled-by-child, scope-children-of-component, scope-class-dynamic-concat-server, scope-class-nullish, scope-custom-element, scope-dev, scope-instances, scope-legacy, scope-own-elements, scope-pseudo-has, scope-select-option, scope-spread-static-class, scope-svelte-element-runtime, scope-svg

## css.scope.per-component

- basic: scope-per-component
- edge: scope-per-component-identical (identical style sheets, different filenames)
- negative: scope-per-component-identical (the .x rule of one component does not apply to an element of the other that gets class x)
- modes: client/server/hydrate
- interactions: keyframes: keyframes-per-component
- dynamic: scope-per-component-identical (class added at runtime)
- branches: different sheets: scope-per-component; identical sheets: scope-per-component-identical
- cited by: scope-per-component, scope-per-component-identical

## css.scope.descendant

- basic: scope-descendant-requires-scope
- edge: scope-mark-combinators, scope-mark-unknown-ancestors
- negative: scope-descendant-requires-scope
- modes: client/server/hydrate
- interactions: global prefix: scope-global-outer
- dynamic: scope-sibling
- branches: descendant, sibling: tests listed
- cited by: scope-descendant-requires-scope, scope-global-outer, scope-mark-combinators, scope-mark-unknown-ancestors, scope-sibling

## css.scope.specificity

- basic: scope-specificity
- edge: scope-specificity-preserved (four type selectors against one class)
- negative: n/a
- modes: client/server/hydrate
- interactions: global prefix: scope-global-outer
- dynamic: n/a: static property of the source
- branches: scoped, unscoped: scope-specificity
- cited by: scope-assorted-selectors, scope-global-outer, scope-specificity, scope-specificity-preserved

## css.scope.specificity-nested

- basic: scope-specificity-nested
- edge: scope-at-rules-nested (the parent rule is reached through a nested @media; :global(div span.k) with specificity (0,1,2), later in the sheet, wins, so the nested rule got no second (0,1,0))
- negative: n/a
- modes: client/server/hydrate
- interactions: nesting: nesting-scope-runtime; nested at-rule: scope-at-rules-nested
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: scope-at-rules-nested, scope-specificity-nested

## css.scope.specificity-is

- basic: scope-specificity-is
- edge: scope-specificity-has-not (:has(...) and :not(...) with a complex argument)
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: :is inside, alone: scope-specificity-is; :has: scope-specificity-has-not; :not: scope-specificity-has-not
- cited by: scope-specificity-has-not, scope-specificity-is

## css.scope.where

- basic: scope-where
- edge: n/a
- negative: scope-where-argument-scoped (:where(p) does not apply to a p of a child component)
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: zero specificity: scope-where; argument scoped: scope-where-argument-scoped
- cited by: scope-where, scope-where-argument-scoped

## css.global.fn

- basic: global-fn-runtime
- edge: global-fn-forms, global-fn-only, global-fn-compound-pseudo, scope-global-outer, scope-global-inner, scope-mark-unknown-ancestors
- negative: n/a
- modes: client/server/hydrate
- interactions: {@html}: scope-global-inner; other components: scope-global-outer; analysis: analysis-global-child-combinator
- dynamic: n/a: static property of the source
- branches: leading, trailing, whole selector: tests listed
- cited by: analysis-global-child-combinator, analysis-global-child-combinator-chain, global-fn-compound-pseudo, global-fn-forms, global-fn-only, global-fn-runtime, scope-global-inner, scope-global-outer, scope-mark-unknown-ancestors

## css.global.fn-compound

- basic: global-fn-compound
- edge: global-fn-compound-pseudo
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: global-fn-compound-added-later (class and attribute added outside the template)
- branches: class, attribute, pseudo-class after :global: tests listed
- cited by: global-fn-compound, global-fn-compound-added-later, global-fn-compound-pseudo

## css.global.fn-list

- basic: global-fn-list
- edge: n/a
- negative: invalid lists: css.global.selector
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: global-fn-list

## css.global.block

- basic: global-block-runtime
- edge: analysis-global-block-cases, analysis-global-block-root
- negative: n/a
- modes: client/server/hydrate
- interactions: keyframes: keyframes-global-block
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: analysis-global-block-cases, analysis-global-block-root, global-block-runtime

## css.global.block-prefixed

- basic: global-block-prefixed-runtime
- edge: analysis-global-block-cases
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: analysis-global-block-cases, global-block-prefixed-runtime

## css.global.block-inline

- basic: global-block-inline-runtime
- edge: analysis-global-block-cases (div :global.x, :global x)
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: X :global Y, X :global.y: global-block-inline-runtime
- cited by: analysis-global-block-cases, global-block-inline-runtime

## css.global.block-nested

- basic: global-block-nested-runtime
- edge: analysis-global-block-nested-cases, analysis-global-block-cases
- negative: analysis-global-block-nested-cases (.unused :global)
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: :global.x and :global { } nested: tests listed
- cited by: analysis-global-block-cases, analysis-global-block-nested-cases, global-block-nested-runtime

## css.global.root

- basic: global-root-runtime
- edge: analysis-root-cases, analysis-host, analysis-view-transition, global-root-has-specificity, syntax-custom-property-values
- negative: analysis-root-cases (:root .unused), analysis-host (:host > span)
- modes: client/server/hydrate
- interactions: :has: global-root-has-specificity; nesting: analysis-root-cases; global block: analysis-global-block-root
- dynamic: global-root-runtime (the own element gets class k at runtime; :root:has(.k) applies only then, not because of a child component element with class k)
- branches: :root, :host, view-transition: tests listed
- cited by: analysis-global-block-root, analysis-global-like, analysis-host, analysis-root-cases, analysis-view-transition, global-root-has-specificity, global-root-runtime, syntax-custom-property-values

## css.global.nested-rules

- basic: global-nested-rules-runtime
- edge: nesting-global-parent-runtime
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: global-nested-rules-runtime, nesting-global-parent-runtime

## css.nesting.scope

- basic: nesting-scope-runtime
- edge: nesting-scope-runtime (specificity: &.on ties with a later :global(div.on.k) rule, so it does not receive a second scope requirement); scope-at-rules-nested (& > b inside a nested @media)
- negative: nesting-scope-runtime (a div.on.k rendered by a child component is not matched by &.on: its outline-style stays unset)
- modes: client/server/hydrate
- interactions: n/a
- dynamic: nesting-scope-runtime (class on added: &.on then applies, observed through outline-style, a non-inherited property that only &.on sets)
- branches: single branch
- cited by: nesting-scope-runtime, scope-at-rules-nested

## css.nesting.implicit

- basic: nesting-scope-runtime
- edge: scope-specificity-nested; scope-at-rules-nested (through a nested @media)
- negative: nesting-scope-runtime (child component element not matched)
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: nesting-scope-runtime, scope-at-rules-nested, scope-specificity-nested

## css.keyframes.scoped

- basic: keyframes-scoped
- edge: keyframes-in-media (inside @media); keyframes-nested-in-rule (inside a style rule)
- edge: tab or line break before the name: keyframes-name-after-line-break (reference defect)
- negative: n/a
- modes: client/server/hydrate
- interactions: at-rules: keyframes-in-media
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: keyframes-in-media, keyframes-nested-in-rule, keyframes-scoped

## css.keyframes.reference

- basic: keyframes-scoped
- edge: keyframes-multiple-names (comma-separated lists, keyword-like names), keyframes-vendor (upper-case property, global rules; the vendor prefix is on the at-rule only), keyframes-vendor-property (vendor-prefixed properties -webkit-animation-name and -webkit-animation, in mixed case), keyframes-in-media, keyframes-reference-space-before-colon (white space before the colon; expected failure of the reference, see the NOTE in sec-css-keyframes); keyframes-nested-in-rule (keyframes at-rule nested in a style rule, at any depth); keyframes-vendor-prefixes-runtime (definition only as @-moz-, @-o-, @-ms-keyframes)
- negative: unknown names: css.keyframes.unknown
- modes: client/server/hydrate
- interactions: global rules: keyframes-vendor; rules in global blocks: keyframes-reference-global-block
- dynamic: n/a: static property of the source
- branches: animation, animation-name, before and after the at-rule: keyframes-scoped; with and without a vendor prefix: keyframes-vendor-property; any rule, global rule, rule in a global block: keyframes-scoped, keyframes-vendor, keyframes-reference-global-block
- cited by: keyframes-in-media, keyframes-multiple-names, keyframes-nested-in-rule, keyframes-reference-global-block, keyframes-reference-space-before-colon, keyframes-reference-token-boundaries, keyframes-scoped, keyframes-unused-kept, keyframes-vendor, keyframes-vendor-prefixes-runtime, keyframes-vendor-property

## css.keyframes.per-component

- basic: keyframes-per-component
- edge: keyframes-per-component-identical (identical style sheets, different filenames)
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: different sheets: keyframes-per-component; identical sheets: keyframes-per-component-identical
- cited by: keyframes-per-component, keyframes-per-component-identical

## css.keyframes.global-prefix

- basic: keyframes-global-prefix
- edge: keyframes-global-no-elements
- negative: n/a
- modes: client/server/hydrate
- interactions: other components: keyframes-global-prefix
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: keyframes-global-no-elements, keyframes-global-prefix

## css.keyframes.global-block

- basic: keyframes-global-block
- edge: n/a
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: keyframes-global-block

## css.keyframes.unknown

- basic: keyframes-unknown
- edge: keyframes-multiple-names (unknown name in a list), keyframes-global-prefix; keyframes-reference-token-boundaries (fade-in, a-fade and fade-out next to the local name fade are unchanged: token boundaries, not substrings); keyframes-vendor-prefixes-runtime (undefined name)
- edge: word inside a string: keyframes-reference-string (reference defect)
- negative: keyframes-reference-token-boundaries (a token containing a local name is not rewritten)
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: keyframes-global-prefix, keyframes-multiple-names, keyframes-reference-token-boundaries, keyframes-unknown

## css.keyframes.vendor

- basic: keyframes-vendor (the @-webkit-keyframes at-rule is renamed and the references are rewritten)
- edge: keyframes-vendor-prefixes-runtime (-moz-, -o- and -ms-: each is the only definition of its name, and the computed animation-name differs from the written name); keyframes-vendor-variants (compile: accepted, not analyzed)
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: -webkit-: keyframes-vendor; -moz-, -o-, -ms-: keyframes-vendor-prefixes-runtime
- cited by: keyframes-vendor, keyframes-vendor-prefixes-runtime, keyframes-vendor-variants

## css.keyframes.unused-exempt

- basic: unused-keyframes-exempt
- edge: keyframes-from-to, keyframes-vendor-variants, keyframes-global-no-elements
- negative: n/a
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: keyframes-unused-kept
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: from/to, percentages: tests listed; kept although no own element uses it: keyframes-unused-kept
- cited by: keyframes-from-to, keyframes-global-no-elements, keyframes-unused-kept, keyframes-vendor-variants, unused-keyframes-exempt

## css.output.external

- basic: output-external
- edge: n/a
- negative: output-external (no style element added; no style element in the server head; comments in the head are not asserted, Annex E)
- modes: client/server/hydrate
- interactions: mixed with an injected component: injected-mixed-components
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: injected-mixed-components, output-external

## css.injected.client

- basic: injected-client
- edge: injected-unused-selectors, injected-not-rendered (imported but not rendered: nothing until first shown)
- negative: n/a
- modes: client/server/hydrate; dev and legacy: injected-dev-legacy; compile option: injected-compile-option
- edge: form named host in the document: injected-client-host-name (reference defect); unmounted before the first effects: injected-destroyed-before-effects
- interactions: n/a
- dynamic: injected-dev-legacy, injected-not-rendered
- branches: svelte:options, compile option: tests listed
- cited by: injected-client, injected-compile-option, injected-dev-legacy, injected-not-rendered, injected-unused-selectors

## css.injected.once

- basic: injected-once
- edge: injected-shadow-root-several (once per target: the document head and each of two shadow roots get one copy)
- negative: n/a
- modes: client/server/hydrate
- interactions: each: injected-once
- dynamic: injected-persist
- branches: same document: injected-once; several targets: injected-shadow-root-several
- cited by: injected-once, injected-persist, injected-shadow-root-several

## css.injected.per-component

- basic: injected-per-component
- edge: injected-mixed-components (external and injected components together)
- negative: injected-mixed-components (the external component adds nothing)
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: injected-mixed-components, injected-per-component

## css.injected.persist

- basic: injected-persist
- edge: n/a
- negative: n/a
- modes: client/server/hydrate; dev and legacy: injected-dev-legacy
- interactions: if: injected-dev-legacy
- dynamic: injected-persist, injected-dev-legacy
- branches: single branch
- cited by: injected-dev-legacy, injected-persist

## css.injected.shadow-root

- basic: injected-shadow-root
- edge: injected-shadow-root-several (two shadow roots and the document)
- negative: n/a
- modes: client and hydrate; no server mode: mount() is called from an attachment, which server rendering does not run
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: injected-shadow-root, injected-shadow-root-several

## css.injected.detached

- basic: injected-detached
- edge: injected-detached (an unconnected element of another document), injected-detached-fragment (a DocumentFragment of another document)
- edge: a element with an href, which has a property host: injected-detached-link (reference defect)
- negative: n/a
- modes: client and hydrate; no server mode: mount() is called from an effect, which server rendering does not run
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: element of the global document, element of another document: injected-detached; DocumentFragment: injected-detached-fragment
- cited by: injected-detached, injected-detached-fragment

## css.injected.other-document

- basic: injected-other-document
- edge: n/a
- negative: n/a
- modes: client and hydrate; no server mode: mount() is called from an effect, which server rendering does not run
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: injected-other-document

## css.injected.server

- basic: injected-client
- edge: injected-server-order (after title), injected-once (once per component), injected-client (the head contains the rule, checked by applying it)
- negative: injected-server-custom-element (custom element: no style), injected-not-rendered (a component that is not rendered adds no style)
- modes: server mode of the runtime tests; dev: injected-dev-legacy
- interactions: mixed components: injected-mixed-components
- dynamic: n/a: server rendering is not updated
- branches: regular component, custom element: tests listed
- cited by: injected-client, injected-mixed-components, injected-not-rendered, injected-once, injected-server-custom-element, injected-server-order, injected-unused-selectors

## css.injected.hydrate

- basic: injected-client
- edge: n/a
- negative: n/a
- modes: hydrate; dev and legacy: injected-dev-legacy
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: injected-client, injected-dev-legacy

## css.nested-style.as-is

- basic: nested-style-as-is
- edge: nested-style-in-head, nested-style-markup (next to a nested script), nested-style-svelte-element-head (svelte:element style)
- negative: nested-style-not-analyzed (no warnings or errors for its content)
- modes: client/server/hydrate
- interactions: svelte:head: nested-style-in-head; svelte:element: nested-style-svelte-element-head
- dynamic: nested-style-svelte-element-head (expression text updated)
- branches: single branch
- cited by: nested-style-as-is, nested-style-each-snippet, nested-style-in-head, nested-style-markup, nested-style-not-analyzed, nested-style-svelte-element-head

## css.nested-style.raw-text

- basic: nested-style-raw-text
- edge: nested-style-each-snippet ({c} inside a snippet), nested-style-markup
- negative: n/a
- modes: client/server/hydrate
- interactions: snippet, each: nested-style-each-snippet
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: nested-style-each-snippet, nested-style-markup, nested-style-raw-text

## css.nested-style.lifecycle

- basic: nested-style-lifecycle
- edge: nested-style-each-snippet (several items, removal of the first and the last, re-insertion)
- negative: nested-style-lifecycle (not applied while removed); nested-style-each-snippet (.blue stops applying when its item is removed)
- modes: client/server/hydrate
- interactions: if: nested-style-lifecycle; each and snippet: nested-style-each-snippet
- dynamic: nested-style-lifecycle (removal and re-insertion), nested-style-each-snippet (a valid nested style applies while its each item exists, and again after re-insertion)
- branches: single branch
- cited by: nested-style-each-snippet, nested-style-lifecycle

## css.nested-style.server

- basic: nested-style-as-is
- edge: nested-style-in-head, nested-style-markup, nested-style-svelte-element-head
- negative: n/a
- modes: server, hydrate
- interactions: svelte:head: nested-style-in-head
- dynamic: n/a: server rendering is not updated
- branches: body, head: tests listed
- cited by: nested-style-as-is, nested-style-in-head, nested-style-markup, nested-style-svelte-element-head

## css.nested-style.element

- basic: nested-style-element-scoped
- edge: n/a
- negative: nested-style-element-scoped (the nested style element of a child component, and a style element outside the component, are not matched)
- modes: client/server/hydrate
- interactions: child component: nested-style-element-scoped
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: nested-style-element-scoped

## css.custom-property.not-prop

- basic: custom-property-not-prop
- edge: custom-property-not-prop-legacy (next to a spread); custom-property-spread-is-prop (boundary: a --x key of a spread object is a prop and produces no wrapper)
- negative: custom-property-spread-is-prop (only literal --name attributes are custom property attributes)
- modes: client/server/hydrate; legacy ($$props, $$restProps): custom-property-not-prop-legacy
- interactions: spread: custom-property-not-prop-legacy
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: custom-property-not-prop, custom-property-not-prop-legacy, custom-property-spread-is-prop

## css.custom-property.wrapper

- basic: custom-property-wrapper
- edge: custom-property-falsy, custom-property-svelte-self, custom-property-svelte-self-dynamic (nested svelte:self wrappers)
- negative: custom-property-wrapper (component without custom properties has no wrapper); custom-property-spread-is-prop (a --x key of a spread object does not produce a wrapper)
- modes: client/server/hydrate; dev: custom-property-wrapper-dev; legacy: custom-property-each-legacy; hmr: custom-property-hmr
- interactions: svelte:component: custom-property-svelte-component; dynamic component: custom-property-dynamic-component; svelte:self: custom-property-svelte-self; each: custom-property-each-legacy
- dynamic: custom-property-each-legacy (instances added and removed)
- branches: HTML, SVG, MathML: see css.custom-property.svg, css.custom-property.mathml
- cited by: custom-property-dynamic-component, custom-property-each-legacy, custom-property-falsy, custom-property-hmr, custom-property-spread-is-prop, custom-property-svelte-component, custom-property-svelte-self, custom-property-svelte-self-dynamic, custom-property-wrapper, custom-property-wrapper-dev

## css.custom-property.svg

- basic: custom-property-svg
- edge: custom-property-svg-inferred-root (namespace inferred for a root fragment)
- negative: n/a
- modes: client/server/hydrate; custom-property-svg-inferred-root: client and server only (the HTML parser creates an HTML g element, so hydration mismatches; see the NOTE in the clause)
- interactions: n/a
- dynamic: custom-property-svg-dynamic (values changed, removed and set again on a g wrapper)
- branches: inside svg, inferred SVG root: tests listed
- cited by: custom-property-svg, custom-property-svg-dynamic, custom-property-svg-inferred-root

## css.custom-property.mathml

- basic: custom-property-mathml
- edge: n/a
- negative: n/a
- modes: server only: jsdom MathML elements have no style property, so the client effect cannot run in the harness (a client test was tried and fails inside jsdom for that reason)
- interactions: n/a
- dynamic: n/a: no client mode available
- branches: single branch
- cited by: custom-property-mathml

## css.custom-property.inherit

- basic: custom-property-wrapper
- edge: custom-property-dynamic-component, custom-property-each-legacy
- negative: n/a
- modes: client/server/hydrate; hmr: custom-property-hmr
- interactions: dynamic component: custom-property-dynamic-component
- dynamic: custom-property-each-legacy
- branches: single branch
- cited by: custom-property-dynamic-component, custom-property-each-legacy, custom-property-hmr, custom-property-svelte-component-undefined, custom-property-svelte-self-dynamic, custom-property-wrapper, custom-property-wrapper-dev

## css.custom-property.dynamic

- basic: custom-property-dynamic
- edge: custom-property-each-legacy, custom-property-svg-dynamic, custom-property-svelte-self-dynamic (nested wrappers updated independently)
- negative: n/a
- modes: client/server/hydrate; dev: custom-property-dynamic-dev; legacy: custom-property-each-legacy
- interactions: svg: custom-property-svg-dynamic; svelte:self: custom-property-svelte-self-dynamic
- dynamic: custom-property-dynamic
- branches: set, change, remove: custom-property-dynamic
- cited by: custom-property-dynamic, custom-property-dynamic-dev, custom-property-each-legacy, custom-property-svelte-self-dynamic, custom-property-svg-dynamic

## css.custom-property.dynamic-component

- basic: custom-property-dynamic-component
- edge: custom-property-svelte-component, custom-property-svelte-component-undefined (switched to undefined and back)
- negative: n/a
- modes: client/server/hydrate
- interactions: svelte:component: custom-property-svelte-component
- dynamic: custom-property-dynamic-component (component replaced), custom-property-svelte-component-undefined (removed and rendered again)
- branches: ComponentElement, svelte:component: tests listed
- cited by: custom-property-dynamic-component, custom-property-svelte-component, custom-property-svelte-component-undefined

## css.custom-property.nullish

- basic: custom-property-dynamic
- edge: custom-property-falsy (0 and false are set; empty, null, undefined are not), custom-property-svelte-self (null on an inner wrapper)
- negative: custom-property-falsy
- modes: client/server/hydrate
- interactions: svelte:self: custom-property-svelte-self
- dynamic: custom-property-dynamic (removed when it becomes nullish)
- branches: null, undefined, empty string: custom-property-dynamic, custom-property-falsy
- cited by: custom-property-dynamic, custom-property-dynamic-dev, custom-property-falsy, custom-property-svelte-self, custom-property-svg-dynamic

## css.custom-property.server

- basic: custom-property-wrapper
- edge: custom-property-escape (quotes escaped), custom-property-falsy, custom-property-mathml, custom-property-svelte-self
- negative: custom-property-escape (no attribute injection)
- modes: server, hydrate; the style attribute of the wrapper is compared by its declarations (split on ; and trimmed), because white space around and between them is implementation-defined (Annex E); the server HTML is parsed with the DOM (_lib/wrapper.js), so the quoting of the attribute does not matter; dev: custom-property-wrapper-dev, custom-property-dynamic-dev
- interactions: svg: custom-property-svg; svelte:component: custom-property-svelte-component
- dynamic: n/a: server rendering is not updated
- branches: HTML, SVG, MathML: tests listed
- cited by: custom-property-dynamic, custom-property-dynamic-component, custom-property-dynamic-dev, custom-property-escape, custom-property-falsy, custom-property-hmr, custom-property-mathml, custom-property-svelte-component, custom-property-svelte-self, custom-property-svelte-self-dynamic, custom-property-svg, custom-property-svg-dynamic, custom-property-svg-inferred-root, custom-property-wrapper, custom-property-wrapper-dev

## Reference test samples

Samples of `sveltejs/svelte/packages/svelte/tests` (at the pinned version) in the scope of this chapter, and where their observable behavior is tested. Every ported test names its sample in its `description`.

Ported (rewritten in the harness format):

- css: every sample whose observable behavior is the set of `css_unused_selector` warnings is ported with its input unchanged as a `compile` or `compile-warning` test with the exact multiset of warning codes: the `siblings-combinator-*` samples (as `analysis-sibling-adjacent-*`), the `general-siblings-combinator-*` samples (as `analysis-sibling-general-*`, `analysis-sibling-render-tag-global`, `analysis-sibling-slot-global`, `analysis-sibling-svelte-element`), has, has-with-render-tag, is, not-selector, not-selector-global, root, host, view-transition, nested-css, nested-css-combinator, nesting-selectors, global-with-nesting, global-local-nested, global-block, global-nested-block, global-with-root, global-head-only, global-with-unused-descendant, global-with-child-combinator(-2), render-tag-loop, css-prune-edge-cases, descendant-selector-unmatched, unused-selector-child-combinator, dynamic-element, dynamic-element-tag, empty-class, class-directive, clsx-*, unused-selector-*, unused-ts-as-expression, attribute-selector-*, unicode-identifier, snippets, snippets-elements, snippet-exported, selectedcontent, unused-comment-close, unused-nested-at-rule, global-keyframes-with-no-elements, keyframes-from-to, keyframes-autoprefixed, comment-html, comment-repeated, comment-with-apostrophe, css-vars, media-query, media-query-word, container-query, supports-*, namespaced-type-selector, empty-rule, empty-rule-dev, unknown-at-rule-with-following-rules, quote-mark-inside-string, special-characters.
- css, as runtime tests that check which elements are styled and which bear the scope: omit-scoping-attribute-attribute-selector-* (scope-mark-attribute-operators), omit-scoping-attribute-class-static, -class-dynamic, -id (scope-mark-class-id), omit-scoping-attribute-whitespace, -whitespace-multiple, -descendant (scope-mark-combinators), omit-scoping-attribute-global-descendants, -multiple-descendants (scope-mark-unknown-ancestors), omit-scoping-attribute-descendant-global-outer, -global-outer-multiple, local-inside-global (scope-global-outer), omit-scoping-attribute-descendant-global-inner, -global-inner-class, -global-inner-multiple, -global-children (scope-global-inner), omit-scoping-attribute, omit-scoping-attribute-global, global, global-local (global-fn-forms), preserve-specificity (scope-specificity-preserved), global-with-class, global-with-data-attribute (global-fn-compound-added-later), at-layer, at-rule-nested-class, unknown-at-rule (scope-at-rules-other), undefined-with-scope (scope-class-nullish), spread (scope-spread-runtime), basic, universal-selector, child-combinator, combinator-child, descendant-selector-non-top-level-outer, nested, selector-list, pseudo-element (scope-assorted-selectors), comment-html-wrapped (syntax-cdo-cdc-runtime), comments-after-last-selector, weird-selectors, double-hyphen, special-characters, comment-with-apostrophe, quote-mark-inside-string (syntax-selectors-runtime), animations (keyframes-multiple-names), keyframes (keyframes-scoped), global-keyframes (keyframes-global-prefix).
- compiler-errors: css (error-not-css), style-unclosed (error-style-content-markup), css-global-block-combinator(-2), css-global-block-declaration, css-global-block-in-pseudoclass, css-global-block-multiple-1, -2, css-global-modifier, css-global-modifier-start-1, -2, css-nesting-selector-root (error-global-block-*, error-nesting-in-global-not-first).
- validator: css-invalid-combinator-selector-1 to -4 (error-leading-combinator-*, error-trailing-combinator-rule), css-invalid-global-placement and -2 to -6 (error-global-middle*, error-global-type-*), css-invalid-global-selector and -2 to -6 (error-global-list-*), css-invalid-global-selector-list (error-global-type-after-pseudo-element), css-invalid-type-selector-placement (error-type-after-global-forms), css-mismatched-quotes (error-mismatched-quotes), invalid-empty-css-declaration (error-empty-declaration-forms).
- runtime-legacy: css and css-space-in-attribute (scope-attribute-space), css-comments (syntax-comments-repeated and syntax-cdo-cdc-runtime cover the same reading), css-vars-escape (custom-property-escape), empty-style-block (syntax-empty-style-element), script-style-non-top-level (nested-style-markup), svg-with-style (scope-svg), attribute-null-classname-with-style, attribute-null-classnames-with-style, attribute-null-func-classname-with-style and attribute-null-func-classnames-with-style (scope-class-value-changes: a class attribute that changes between null, a string and the result of a function call keeps the scope), spread-element-scope (scope-spread-static-class).
- runtime-runes: component-css-props-falsy (custom-property-falsy), dynamic-component-css-props (custom-property-svelte-component), svelte-element-css-hash (scope-svelte-element-class-directive), svelte-element-custom-element-css-hash (scope-custom-element).
- runtime-browser: component-css-custom-properties (custom-property-wrapper), component-css-custom-properties-dynamic (custom-property-dynamic), component-css-custom-properties-dynamic-svg (custom-property-svg-dynamic), css-props-dynamic-component (custom-property-dynamic-component), svelte-component-css-custom-properties (custom-property-svelte-component), svelte-component-css-custom-properties-dynamic (custom-property-dynamic and custom-property-svelte-component cover updates of the values and svelte:component), svelte-component-css-custom-properties2 (custom-property-svelte-component-undefined), svelte-self-css-custom-properties and svelte-self-css-custom-properties2 (custom-property-svelte-self, custom-property-svelte-component-undefined), svelte-self-css-custom-properties-dynamic (custom-property-svelte-self-dynamic). The ports compare the wrapper's declarations rather than its style attribute text, and do not compare the scope classes in the expected HTML.
- hydration: head-css-no-class (analysis-svelte-head-runtime), svelte-head-dynamic-style (nested-style-svelte-element-head), css-props-hmr (custom-property-hmr).
- server-side-rendering: css and css-injected-options (injected-client), css-empty (output-external), css-injected-options-nested (injected-mixed-components), css-injected-options-minify and css-injected-unused-selector-comma-in-comment (injected-unused-selectors), option-scoped-class and select-value-scoped-class (scope-select-option), head-raw-elements-content (scope-class-dynamic-concat-server: class="{dynamic} baz" keeps its classes and bears the scope in server output).

Not ported:

- css custom-css-hash: n/a: it checks the scope class produced by a `cssHash` function, which is implementation-defined (Annex E).
- css directive-special-character: ported by 14-element-directives (class-css-special-character); the escape it uses is covered here by analysis-identifier-escapes-class-directive.
- The expected CSS text (`expected.css`) and the `hasGlobal` flag of the css samples: n/a: the text of the returned CSS and the fields of the CSS result are implementation-defined (Annex E). Their observable content (which elements each rule matches) is tested by the runtime tests above.
- runtime-runes svelte-meta-css-wrapper: its `__svelte_meta` assertions are n/a (a dev-only internal of the reference); its observable part, the wrapper markup and the inherited custom property in dev mode, is ported as custom-property-wrapper-dev (custom-property-dynamic-dev covers updates in dev mode).
- runtime-runes custom-element-injected-styles: 19-custom-elements (`ce.`).
- runtime-legacy attribute-null-* without style, transition-css-*, animation-css, inline-style-*: 02-markup, 13-transitions and 14-element-directives.
- compiler-errors multiple-styles, style-unclosed-eof; attribute-unique-style: 01-source-text and 14-element-directives.
