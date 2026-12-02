# Facets: 17-styling

For each requirement of `spec/17-styling`, the facets of completeness and the tests that cover them (directory names under this folder), or `n/a` with a reason.

Facets: **basic** (positive case), **edge** (boundary values and edge inputs), **negative** (error or must-not paths), **modes** (client, server, hydrate; dev; runes and legacy; experimental.async), **interactions** (with other constructs), **dynamic** (updates, removal, re-insertion), **branches** (one test per observable algorithm branch).

Unless restricted by `modes`, every `runtime` test runs in client, server and hydrate mode, so "client/server/hydrate" names one test that runs in all three. Requirements about the style sheet (syntax, early errors, analysis, warnings) are compile-time: their result does not depend on the compilation target or on `dev`, and they are the same in runes and legacy mode, because the style sheet is not affected by the mode. Their runtime consequences are tested through the `scope-*` tests.

The scope that an element bears is observed without asserting the scope class name: a test adds a probe class to the element and checks whether a scoped `.probe` rule of the component then applies (for example `scope-mark-attribute-operators`).

## css.syntax.accept

- basic: syntax-assorted
- edge: syntax-empty-style-element (empty style sheet), syntax-comments-repeated, syntax-comment-apostrophe, syntax-comment-between-selectors, syntax-identifier-argument, analysis-escapes-hex (unicode and escapes), syntax-escape-out-of-range (escape above U+10FFFF), syntax-at-* (@charset, @font-face, @import, @namespace, @page, nested @page, @supports), syntax-media-queries, syntax-media-query-words, syntax-container-queries, syntax-namespace-prefix, syntax-empty-rule, syntax-unknown-at-rule-in-block
- negative: see the error requirements below
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: syntax-empty-style-element, syntax-selectors-runtime (client/server/hydrate); dev: syntax-empty-rule-dev
- interactions: nested rules: syntax-assorted; at-rules: syntax-at-*
- dynamic: n/a: static property of the source
- branches: top-level separators, at-rules with and without block, rules: syntax-assorted
- cited by: analysis-escapes-hex, syntax-assorted, syntax-at-charset, syntax-at-font-face, syntax-at-import, syntax-at-namespace, syntax-at-page, syntax-at-page-nested, syntax-at-supports, syntax-comment-apostrophe, syntax-comment-between-selectors, syntax-comments-repeated, syntax-container-queries, syntax-empty-rule, syntax-empty-rule-dev, syntax-empty-style-element, syntax-escape-out-of-range, syntax-identifier-argument, syntax-media-queries, syntax-media-query-words, syntax-namespace-prefix, syntax-selectors-runtime, syntax-unknown-at-rule-in-block, unused-list-comment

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
- branches: after @/#/./:, attribute name, compound start, empty list: the tests listed under edge
- cited by: error-not-css, error-style-content-markup, syntax-cdo-in-block, syntax-comment-inside-selector, syntax-expected-identifier-after-comma, syntax-expected-identifier-digit, syntax-expected-identifier-not-css, syntax-expected-identifier-string-argument, syntax-missing-comma

## css.syntax.trailing-combinator

- basic: syntax-trailing-combinator
- edge: syntax-trailing-combinator-list (before a comma), error-trailing-combinator-rule
- negative: every case is negative; leading combinator: css.selector.leading-combinator
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: before {, before ,: the two tests
- cited by: error-trailing-combinator-rule, syntax-trailing-combinator, syntax-trailing-combinator-list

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
- branches: selector, value, string, attribute value: one test each
- cited by: error-mismatched-quotes, syntax-eof-attribute-value, syntax-eof-comment-in-string, syntax-eof-selector, syntax-unexpected-eof-block, syntax-unexpected-eof-string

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
- negative: near miss: global-placement-ok
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: middle with and without pseudo-class/pseudo-element: tests listed
- cited by: error-global-middle, error-global-middle-pseudo, error-global-middle-pseudo-element, global-placement, global-placement-ok, global-placement-pseudo

## css.global.selector-list

- basic: global-selector-list, error-global-type-not-first
- edge: global-selector-list-second, error-global-type-compound-not-first, error-global-type-after-pseudo-element
- negative: near misses: global-selector-list-ok, error-global-type-not-first-after-ok (its accepted prefix)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: after class, after pseudo-element: tests listed
- cited by: error-global-type-after-pseudo-element, error-global-type-compound-not-first, error-global-type-not-first, error-global-type-not-first-after-ok, global-selector-list, global-selector-list-ok, global-selector-list-second

## css.global.type-after

- basic: global-type-after
- edge: global-universal-after (*), error-type-after-global-forms
- negative: near misses: global-type-after-class-ok, error-type-after-global-forms (its accepted prefix)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: type, universal: one test each
- cited by: error-type-after-global-forms, global-type-after, global-type-after-class-ok, global-universal-after

## css.global.selector

- basic: global-selector, error-global-list-descendant
- edge: global-selector-compound, error-global-list-nested-is, error-global-list-attribute, error-global-list-escaped-paren (commas that are not list separators), error-global-list-before-descendant, error-global-list-pseudo-element
- negative: near miss: global-selector-standalone-ok
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: more than one relative selector, more than one simple selector: tests listed
- cited by: error-global-list-attribute, error-global-list-before-descendant, error-global-list-descendant, error-global-list-escaped-paren, error-global-list-nested-is, error-global-list-pseudo-element, global-selector, global-selector-compound, global-selector-standalone-ok

## css.nesting.placement

- basic: nesting-placement
- edge: nesting-placement-global-list, nesting-placement-global-not-first, error-nesting-in-global-not-first
- negative: nesting-placement-media (top-level @media); near miss: nesting-placement-ok
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: at-rules: nesting-placement-media
- dynamic: n/a: static property of the source
- branches: plain, in :global(...) first and not first: tests listed
- cited by: error-nesting-in-global-not-first, nesting-placement, nesting-placement-global-list, nesting-placement-global-not-first, nesting-placement-media, nesting-placement-ok

## css.selector.leading-combinator

- basic: leading-combinator
- edge: error-leading-combinator-sibling (+), error-leading-combinator-after-ok
- negative: leading-combinator-media, error-leading-combinator-in-media; near miss: leading-combinator-nested-ok
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: at-rules: leading-combinator-media
- dynamic: n/a: static property of the source
- branches: top level, in at-rule, nested: tests listed
- cited by: error-leading-combinator-after-ok, error-leading-combinator-in-media, error-leading-combinator-sibling, leading-combinator, leading-combinator-media, leading-combinator-nested-ok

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
- edge: analysis-escapes-hex (hex escapes with optional white space, line breaks), analysis-attribute-name-escape (expected failure of the reference)
- negative: analysis-escapes-hex (\61  sdf with two spaces is unused)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: class: directive names: analysis-identifier-escapes-class-directive
- dynamic: n/a: static property of the source
- branches: type, class, id, attribute names: tests listed
- cited by: analysis-attribute-name-escape, analysis-escapes-hex, analysis-identifier-escapes, analysis-identifier-escapes-class-directive, analysis-prune-edge-cases, syntax-selectors-runtime

## css.analysis.class-dynamic

- basic: analysis-class-dynamic
- edge: analysis-class-dynamic-concat, analysis-class-concat-ternary, analysis-class-ternary, analysis-class-ternary-concat, analysis-class-ternary-nested, analysis-class-unknown, analysis-class-ternary-unknown
- negative: analysis-class-ternary (.maybeactive unused)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-mark-class-id, scope-mark-unknown-ancestors, scope-async
- interactions: object/array: see css.analysis.class-object-array
- dynamic: scope-mark-class-id (class added later on a scoped element)
- branches: known values, unknown values, more than 20 combinations: analysis-class-dynamic-concat, analysis-class-unknown
- cited by: analysis-class-array-unknown, analysis-class-concat-ternary, analysis-class-dynamic, analysis-class-dynamic-concat, analysis-class-object-computed-unknown, analysis-class-object-spread-unknown, analysis-class-ternary, analysis-class-ternary-concat, analysis-class-ternary-nested, analysis-class-ternary-unknown, analysis-class-unknown, scope-async, scope-global-inner, scope-mark-class-id, scope-mark-unknown-ancestors, scope-svelte-element-class-directive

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
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: array, object, spread property, computed key: tests listed
- cited by: analysis-class-array-unknown, analysis-class-object-array, analysis-class-object-array-prune, analysis-class-object-computed-unknown, analysis-class-object-spread-unknown

## css.analysis.spread

- basic: analysis-spread
- edge: analysis-sibling-spread
- negative: n/a: a spread always might match
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-spread-runtime
- interactions: sibling combinators: analysis-sibling-spread
- dynamic: scope-spread-runtime (spread object replaced)
- branches: single branch
- cited by: analysis-sibling-spread, analysis-spread, scope-spread-runtime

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
- edge: analysis-attribute-boolean, analysis-attribute-name-only, analysis-attribute-unquoted, analysis-attribute-empty-value, analysis-attribute-word-whitespace, analysis-attribute-ts-as, analysis-attribute-quote-in-value (expected failure of the reference), analysis-attribute-name-escape (expected failure)
- negative: analysis-attribute-operators, scope-mark-attribute-operators (non-matching elements not scoped)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-mark-attribute-operators, scope-attribute-space
- interactions: spread, directives: see css.analysis.spread, css.analysis.attribute-directives
- dynamic: n/a: static property of the source
- branches: =, ~=, |=, ^=, $=, *=, no value: scope-mark-attribute-operators
- cited by: analysis-attribute-boolean, analysis-attribute-empty-value, analysis-attribute-name-escape, analysis-attribute-name-only, analysis-attribute-operators, analysis-attribute-quote-in-value, analysis-attribute-ts-as, analysis-attribute-unquoted, analysis-attribute-word-whitespace, analysis-prune-edge-cases, scope-attribute-space, scope-mark-attribute-operators, syntax-special-characters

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
- edge: analysis-attribute-open-details, analysis-attribute-open-dialog
- negative: n/a: no negative branch
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: bind:open: analysis-attribute-bind
- dynamic: n/a: static property of the source
- branches: details, dialog: one test each
- cited by: analysis-attribute-open, analysis-attribute-open-details, analysis-attribute-open-dialog

## css.analysis.attribute-directives

- basic: analysis-attribute-directives
- edge: analysis-attribute-bind, analysis-attribute-class-style-directive
- negative: n/a
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: bind:, style:, class: (for [class]): tests listed
- cited by: analysis-attribute-bind, analysis-attribute-class-style-directive, analysis-attribute-directives

## css.analysis.pseudo

- basic: analysis-pseudo
- edge: scope-assorted-selectors (pseudo-element, :first-child)
- negative: n/a: pseudo-classes never prevent a match
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-assorted-selectors
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: pseudo-class, pseudo-element: analysis-pseudo
- cited by: analysis-pseudo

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
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); runtime: scope-sibling; legacy slots: analysis-sibling-*-slot-*, analysis-sibling-*-nested-slots*
- interactions: if: analysis-sibling-*-if*; each: -each*; await: -await*; key: -key; render tags: -render-tag, analysis-sibling-render-tag-global; components: analysis-sibling-adjacent-component*; slots: -slot*; svelte:element: analysis-sibling-svelte-element; svelte:component: analysis-sibling-svelte-component (expected failure of the reference); spread: analysis-sibling-spread; column combinator: analysis-column-combinator
- dynamic: scope-sibling (block content appears)
- branches: + and ~ through every block kind, exhaustive and not: tests listed
- cited by: analysis-column-combinator, analysis-recursive-snippets, analysis-recursive-snippets-loop, analysis-sibling-adjacent, analysis-sibling-adjacent-await, analysis-sibling-adjacent-await-not-exhaustive, analysis-sibling-adjacent-component, analysis-sibling-adjacent-component-children, analysis-sibling-adjacent-component-snippet, analysis-sibling-adjacent-each, analysis-sibling-adjacent-each-boundary, analysis-sibling-adjacent-each-else, analysis-sibling-adjacent-each-else-nested, analysis-sibling-adjacent-each-nested, analysis-sibling-adjacent-global, analysis-sibling-adjacent-if, analysis-sibling-adjacent-if-each, analysis-sibling-adjacent-if-not-exhaustive, analysis-sibling-adjacent-key, analysis-sibling-adjacent-nested-slots, analysis-sibling-adjacent-nested-slots-flattened, analysis-sibling-adjacent-render-tag, analysis-sibling-adjacent-slot-attribute, analysis-sibling-adjacent-slot-fallback-after, analysis-sibling-adjacent-slot-fallback-before, analysis-sibling-adjacent-slot-fallback-missing, analysis-sibling-adjacent-slot-named-between, analysis-sibling-adjacent-slots-between, analysis-sibling-adjacent-universal, analysis-sibling-each, analysis-sibling-general, analysis-sibling-general-await, analysis-sibling-general-await-not-exhaustive, analysis-sibling-general-each, analysis-sibling-general-each-boundary, analysis-sibling-general-each-else, analysis-sibling-general-each-else-nested, analysis-sibling-general-each-nested, analysis-sibling-general-if, analysis-sibling-general-if-each, analysis-sibling-general-if-not-exhaustive, analysis-sibling-general-key, analysis-sibling-general-nested-slots, analysis-sibling-general-nested-slots-flattened, analysis-sibling-general-render-tag, analysis-sibling-general-slot-attribute, analysis-sibling-general-slot-fallback-after, analysis-sibling-general-slot-fallback-before, analysis-sibling-general-slots-between, analysis-sibling-general-universal, analysis-sibling-if, analysis-sibling-render-tag, analysis-sibling-render-tag-global, analysis-sibling-slot-global, analysis-sibling-spread, analysis-sibling-svelte-component, analysis-sibling-svelte-element, scope-sibling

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
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: local argument, global argument, complex argument: analysis-is-cases
- cited by: analysis-global-is, analysis-is-cases, analysis-is-complex, analysis-is-where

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
- modes: client/server/hydrate: every runtime test; dev: scope-dev; legacy: scope-legacy
- interactions: svelte:element: scope-svelte-element-class-directive; :global compounds: global-fn-compound-added-later
- dynamic: scope-mark (classes added later), scope-class-value-changes
- branches: scoped, not scoped: scope-mark
- cited by: global-fn-compound-added-later, scope-class-nullish, scope-class-value-changes, scope-mark, scope-mark-attribute-operators, scope-mark-class-id, scope-mark-combinators, scope-mark-unknown-ancestors, scope-svelte-element-class-directive

## css.scope.mark-stable

- basic: scope-mark-stable
- edge: scope-class-value-changes (null, undefined, numbers, objects)
- negative: n/a
- modes: client/server/hydrate; dev: scope-dev; legacy: scope-legacy
- interactions: spread: scope-spread-runtime; class: directive: scope-svelte-element-class-directive
- dynamic: scope-mark-stable, scope-class-value-changes, scope-spread-runtime
- branches: class attribute, spread, class: directive: tests listed
- cited by: scope-class-value-changes, scope-dev, scope-legacy, scope-mark-stable, scope-spread-runtime, scope-svelte-element-class-directive

## css.unused.warning

- basic: unused-basic
- edge: unused-class, unused-nested-at-rule, syntax-empty-rule (empty used rule not reported)
- negative: used-basic (not reported)
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); dev: syntax-empty-rule-dev; legacy: unused-ignore-legacy
- interactions: every analysis test with css_unused_selector
- dynamic: n/a: static property of the source
- branches: used, unused: unused-basic, used-basic
- cited by: analysis-attribute-case-flags, analysis-attribute-empty-value, analysis-attribute-ts-as, analysis-child-combinator-unused, analysis-child-component, analysis-class-concat-ternary, analysis-class-directive-cases, analysis-class-empty, analysis-class-object-array-prune, analysis-class-ternary, analysis-class-ternary-concat, analysis-class-ternary-nested, analysis-descendant-unmatched, analysis-escapes-hex, analysis-global-block-cases, analysis-global-block-nested-cases, analysis-has-cases, analysis-has-render-tag, analysis-host, analysis-is-cases, analysis-nesting-cases, analysis-nesting-combinator, analysis-nesting-in-has, analysis-not-cases, analysis-prune-edge-cases, analysis-root-cases, analysis-sibling-adjacent, analysis-sibling-adjacent-await, analysis-sibling-adjacent-component, analysis-sibling-adjacent-each-boundary, analysis-sibling-adjacent-each-else, analysis-sibling-adjacent-each-else-nested, analysis-sibling-adjacent-each-nested, analysis-sibling-adjacent-global, analysis-sibling-adjacent-if, analysis-sibling-adjacent-if-each, analysis-sibling-adjacent-if-not-exhaustive, analysis-sibling-adjacent-key, analysis-sibling-adjacent-slot-attribute, analysis-sibling-adjacent-universal, analysis-sibling-general, analysis-sibling-general-await, analysis-sibling-general-each-else, analysis-sibling-general-each-else-nested, analysis-sibling-general-if, analysis-sibling-general-if-each, analysis-sibling-general-if-not-exhaustive, analysis-sibling-general-slot-attribute, analysis-sibling-general-universal, analysis-sibling-render-tag-global, analysis-sibling-slot-global, analysis-sibling-svelte-element, analysis-snippet-cases, analysis-svelte-element-class, syntax-empty-rule, syntax-empty-rule-dev, unused-basic, unused-class, unused-comment-close, unused-global-with-local-descendant, unused-ignore-not-adjacent, unused-ignore-other-code, unused-list-between, unused-list-comment, unused-list-leading, unused-list-multiple, unused-list-trailing, unused-nested-at-rule, used-basic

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
- negative: unused-ignore-css-comment, unused-ignore-not-adjacent, unused-ignore-other-code
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client"); legacy: unused-ignore-legacy
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: comment before style, not adjacent, other code, CSS comment: tests listed
- cited by: unused-ignore, unused-ignore-css-comment, unused-ignore-legacy, unused-ignore-not-adjacent, unused-ignore-other-code, unused-ignore-several-codes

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
- edge: scope-at-rules-container
- negative: scope-at-rules (child component not matched)
- modes: client/server/hydrate
- interactions: syntax: syntax-media-queries, syntax-container-queries, syntax-at-supports
- dynamic: n/a: static property of the source
- branches: @media, @supports, @layer, @container: the two tests
- cited by: scope-at-rules, scope-at-rules-container, scope-at-rules-other, syntax-at-supports, syntax-container-queries, syntax-media-queries, syntax-media-query-words

## css.scope.at-rules-other

- basic: scope-at-rules-other
- edge: scope-at-rules-kept (@font-face, @page, @property, @counter-style)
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
- interactions: component children: scope-blocks-dynamic (the wrapper element of the child is not styled)
- dynamic: scope-blocks-dynamic
- branches: child, parent, {@html}: tests listed
- cited by: scope-attribute-space, scope-blocks-dynamic, scope-child-component, scope-dev, scope-html-tag, scope-legacy, scope-parent-component, scope-pseudo-not

## css.scope.own-elements

- basic: scope-own-elements
- edge: scope-class-nullish, scope-svg, scope-custom-element, scope-select-option, scope-assorted-selectors
- negative: n/a
- modes: client/server/hydrate; dev: scope-dev; legacy: scope-legacy, injected-dev-legacy; experimental.async: scope-async
- interactions: if/each/key/snippet/boundary/svelte:element/component children: scope-blocks-dynamic; instances: scope-instances; svelte:element: scope-svelte-element-runtime
- dynamic: scope-blocks-dynamic (created by updates, re-inserted), scope-async
- branches: single branch
- cited by: global-fn-forms, scope-assorted-selectors, scope-async, scope-blocks-dynamic, scope-children-of-component, scope-class-nullish, scope-custom-element, scope-dev, scope-instances, scope-legacy, scope-own-elements, scope-pseudo-has, scope-select-option, scope-svelte-element-runtime, scope-svg

## css.scope.per-component

- basic: scope-per-component
- edge: n/a
- negative: n/a
- modes: client/server/hydrate
- interactions: keyframes: keyframes-per-component
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: scope-per-component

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
- edge: n/a
- negative: n/a
- modes: client/server/hydrate
- interactions: nesting: nesting-scope-runtime
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: scope-specificity-nested

## css.scope.specificity-is

- basic: scope-specificity-is
- edge: n/a
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: :is inside, alone: scope-specificity-is
- cited by: scope-specificity-is

## css.scope.where

- basic: scope-where
- edge: n/a
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: scope-where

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
- dynamic: n/a: static property of the source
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
- edge: n/a
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: nesting-scope-runtime (class added)
- branches: single branch
- cited by: nesting-scope-runtime

## css.nesting.implicit

- basic: nesting-scope-runtime
- edge: scope-specificity-nested
- negative: nesting-scope-runtime (child component element not matched)
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: nesting-scope-runtime, scope-specificity-nested

## css.keyframes.scoped

- basic: keyframes-scoped
- edge: keyframes-in-media (inside @media)
- negative: n/a
- modes: client/server/hydrate
- interactions: at-rules: keyframes-in-media
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: keyframes-in-media, keyframes-scoped

## css.keyframes.reference

- basic: keyframes-scoped
- edge: keyframes-multiple-names (comma-separated lists, keyword-like names), keyframes-vendor (upper case, vendor prefix, global rules), keyframes-in-media
- negative: unknown names: css.keyframes.unknown
- modes: client/server/hydrate
- interactions: global rules: keyframes-vendor
- dynamic: n/a: static property of the source
- branches: animation, animation-name, before and after the at-rule: keyframes-scoped
- cited by: keyframes-in-media, keyframes-multiple-names, keyframes-scoped, keyframes-vendor

## css.keyframes.per-component

- basic: keyframes-per-component
- edge: n/a
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: keyframes-per-component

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
- edge: keyframes-multiple-names (unknown name in a list), keyframes-global-prefix
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: keyframes-global-prefix, keyframes-multiple-names, keyframes-unknown

## css.keyframes.vendor

- basic: keyframes-vendor
- edge: keyframes-vendor-variants (-moz-, -o-)
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: keyframes-vendor, keyframes-vendor-variants

## css.keyframes.unused-exempt

- basic: unused-keyframes-exempt
- edge: keyframes-from-to, keyframes-vendor-variants, keyframes-global-no-elements
- negative: n/a
- modes: compile-time: the result does not depend on the target, dev or the mode (compile kinds compile with generate: "client")
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: from/to, percentages: tests listed
- cited by: keyframes-from-to, keyframes-global-no-elements, keyframes-vendor-variants, unused-keyframes-exempt

## css.output.external

- basic: output-external
- edge: n/a
- negative: output-external (no style element, empty head)
- modes: client/server/hydrate
- interactions: mixed with an injected component: injected-mixed-components
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: injected-mixed-components, output-external, scope-own-elements

## css.injected.client

- basic: injected-client
- edge: injected-unused-selectors
- negative: n/a
- modes: client/server/hydrate; dev and legacy: injected-dev-legacy; compile option: injected-compile-option
- interactions: n/a
- dynamic: injected-dev-legacy
- branches: svelte:options, compile option: tests listed
- cited by: injected-client, injected-compile-option, injected-dev-legacy, injected-unused-selectors

## css.injected.once

- basic: injected-once
- edge: n/a
- negative: n/a
- modes: client/server/hydrate
- interactions: each: injected-once
- dynamic: injected-persist
- branches: single branch
- cited by: injected-once, injected-persist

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
- edge: n/a
- negative: n/a
- modes: client only: there is no shadow root in server rendering or hydration of the test target
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: injected-shadow-root

## css.injected.detached

- basic: injected-detached
- edge: n/a
- negative: n/a
- modes: client only: mount into a detached node
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: injected-detached

## css.injected.other-document

- basic: injected-other-document
- edge: n/a
- negative: n/a
- modes: client only: mount into another document
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: injected-other-document

## css.injected.server

- basic: injected-client
- edge: injected-server-order (after title), injected-once (once per component)
- negative: injected-server-custom-element (custom element: no style)
- modes: server mode of the runtime tests; dev: injected-dev-legacy
- interactions: mixed components: injected-mixed-components
- dynamic: n/a: server rendering is not updated
- branches: regular component, custom element: tests listed
- cited by: injected-client, injected-mixed-components, injected-once, injected-server-custom-element, injected-server-order, injected-unused-selectors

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
- cited by: nested-style-as-is, nested-style-in-head, nested-style-markup, nested-style-not-analyzed, nested-style-svelte-element-head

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
- edge: n/a
- negative: nested-style-lifecycle (not applied while removed)
- modes: client/server/hydrate
- interactions: if: nested-style-lifecycle; each and snippet: nested-style-each-snippet
- dynamic: nested-style-lifecycle (removal and re-insertion), nested-style-each-snippet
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
- negative: n/a
- modes: client/server/hydrate
- interactions: n/a
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: nested-style-element-scoped

## css.custom-property.not-prop

- basic: custom-property-not-prop
- edge: custom-property-not-prop-legacy (next to a spread)
- negative: n/a
- modes: client/server/hydrate; legacy ($$props, $$restProps): custom-property-not-prop-legacy
- interactions: spread: custom-property-not-prop-legacy
- dynamic: n/a: static property of the source
- branches: single branch
- cited by: custom-property-not-prop, custom-property-not-prop-legacy

## css.custom-property.wrapper

- basic: custom-property-wrapper
- edge: custom-property-falsy, custom-property-svelte-self
- negative: custom-property-wrapper (component without custom properties has no wrapper)
- modes: client/server/hydrate; legacy: custom-property-each-legacy; hmr: custom-property-hmr
- interactions: svelte:component: custom-property-svelte-component; dynamic component: custom-property-dynamic-component; svelte:self: custom-property-svelte-self; each: custom-property-each-legacy
- dynamic: custom-property-each-legacy (instances added and removed)
- branches: HTML, SVG, MathML: see css.custom-property.svg, css.custom-property.mathml
- cited by: custom-property-dynamic-component, custom-property-each-legacy, custom-property-falsy, custom-property-hmr, custom-property-svelte-component, custom-property-svelte-self, custom-property-wrapper

## css.custom-property.svg

- basic: custom-property-svg
- edge: custom-property-svg-inferred-root (namespace inferred for a root fragment)
- negative: n/a
- modes: client/server/hydrate; custom-property-svg-inferred-root: client and server only (the HTML parser creates an HTML g element, so hydration mismatches; see the NOTE in the clause)
- interactions: n/a
- dynamic: n/a
- branches: inside svg, inferred SVG root: tests listed
- cited by: custom-property-svg, custom-property-svg-inferred-root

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
- cited by: custom-property-dynamic-component, custom-property-each-legacy, custom-property-hmr, custom-property-wrapper

## css.custom-property.dynamic

- basic: custom-property-dynamic
- edge: custom-property-each-legacy
- negative: n/a
- modes: client/server/hydrate; legacy: custom-property-each-legacy
- interactions: n/a
- dynamic: custom-property-dynamic
- branches: set, change, remove: custom-property-dynamic
- cited by: custom-property-dynamic, custom-property-each-legacy

## css.custom-property.dynamic-component

- basic: custom-property-dynamic-component
- edge: custom-property-svelte-component
- negative: n/a
- modes: client/server/hydrate
- interactions: svelte:component: custom-property-svelte-component
- dynamic: custom-property-dynamic-component (component replaced)
- branches: ComponentElement, svelte:component: tests listed
- cited by: custom-property-dynamic-component, custom-property-svelte-component

## css.custom-property.nullish

- basic: custom-property-dynamic
- edge: custom-property-falsy (0 and false are set; empty, null, undefined are not), custom-property-svelte-self (null on an inner wrapper)
- negative: custom-property-falsy
- modes: client/server/hydrate
- interactions: svelte:self: custom-property-svelte-self
- dynamic: custom-property-dynamic (removed when it becomes nullish)
- branches: null, undefined, empty string: custom-property-dynamic, custom-property-falsy
- cited by: custom-property-dynamic, custom-property-falsy, custom-property-svelte-self

## css.custom-property.server

- basic: custom-property-wrapper
- edge: custom-property-escape (quotes escaped), custom-property-falsy, custom-property-mathml, custom-property-svelte-self
- negative: custom-property-escape (no attribute injection)
- modes: server, hydrate
- interactions: svg: custom-property-svg; svelte:component: custom-property-svelte-component
- dynamic: n/a: server rendering is not updated
- branches: HTML, SVG, MathML: tests listed
- cited by: custom-property-dynamic-component, custom-property-escape, custom-property-falsy, custom-property-hmr, custom-property-mathml, custom-property-svelte-component, custom-property-svelte-self, custom-property-svg, custom-property-svg-inferred-root, custom-property-wrapper

## Reference test samples

Samples of `sveltejs/svelte/packages/svelte/tests` (at the pinned version) in the scope of this chapter, and where their observable behavior is tested. Every ported test names its sample in its `description`.

Ported (rewritten in the harness format):

- css: every sample whose observable behavior is the set of `css_unused_selector` warnings is ported with its input unchanged as a `compile` or `compile-warning` test with the exact multiset of warning codes: the `siblings-combinator-*` samples (as `analysis-sibling-adjacent-*`), the `general-siblings-combinator-*` samples (as `analysis-sibling-general-*`, `analysis-sibling-render-tag-global`, `analysis-sibling-slot-global`, `analysis-sibling-svelte-element`), has, has-with-render-tag, is, not-selector, not-selector-global, root, host, view-transition, nested-css, nested-css-combinator, nesting-selectors, global-with-nesting, global-local-nested, global-block, global-nested-block, global-with-root, global-head-only, global-with-unused-descendant, global-with-child-combinator(-2), render-tag-loop, css-prune-edge-cases, descendant-selector-unmatched, unused-selector-child-combinator, dynamic-element, dynamic-element-tag, empty-class, class-directive, clsx-*, unused-selector-*, unused-ts-as-expression, attribute-selector-*, unicode-identifier, snippets, snippets-elements, snippet-exported, selectedcontent, unused-comment-close, unused-nested-at-rule, global-keyframes-with-no-elements, keyframes-from-to, keyframes-autoprefixed, comment-html, comment-repeated, comment-with-apostrophe, css-vars, media-query, media-query-word, container-query, supports-*, namespaced-type-selector, empty-rule, empty-rule-dev, unknown-at-rule-with-following-rules, quote-mark-inside-string, special-characters.
- css, as runtime tests that check which elements are styled and which bear the scope: omit-scoping-attribute-attribute-selector-* (scope-mark-attribute-operators), omit-scoping-attribute-class-static, -class-dynamic, -id (scope-mark-class-id), omit-scoping-attribute-whitespace, -whitespace-multiple, -descendant (scope-mark-combinators), omit-scoping-attribute-global-descendants, -multiple-descendants (scope-mark-unknown-ancestors), omit-scoping-attribute-descendant-global-outer, -global-outer-multiple, local-inside-global (scope-global-outer), omit-scoping-attribute-descendant-global-inner, -global-inner-class, -global-inner-multiple, -global-children (scope-global-inner), omit-scoping-attribute, omit-scoping-attribute-global, global, global-local (global-fn-forms), preserve-specificity (scope-specificity-preserved), global-with-class, global-with-data-attribute (global-fn-compound-added-later), at-layer, at-rule-nested-class, unknown-at-rule (scope-at-rules-other), undefined-with-scope (scope-class-nullish), spread (scope-spread-runtime), basic, universal-selector, child-combinator, combinator-child, descendant-selector-non-top-level-outer, nested, selector-list, pseudo-element (scope-assorted-selectors), comment-html-wrapped (syntax-cdo-cdc-runtime), comments-after-last-selector, weird-selectors, double-hyphen, special-characters, comment-with-apostrophe, quote-mark-inside-string (syntax-selectors-runtime), animations (keyframes-multiple-names), keyframes (keyframes-scoped), global-keyframes (keyframes-global-prefix).
- compiler-errors: css (error-not-css), style-unclosed (error-style-content-markup), css-global-block-combinator(-2), css-global-block-declaration, css-global-block-in-pseudoclass, css-global-block-multiple-1, -2, css-global-modifier, css-global-modifier-start-1, -2, css-nesting-selector-root (error-global-block-*, error-nesting-in-global-not-first).
- validator: css-invalid-combinator-selector-1 to -4 (error-leading-combinator-*, error-trailing-combinator-rule), css-invalid-global-placement and -2 to -6 (error-global-middle*, error-global-type-*), css-invalid-global-selector and -2 to -6 (error-global-list-*), css-invalid-global-selector-list (error-global-type-after-pseudo-element), css-invalid-type-selector-placement (error-type-after-global-forms), css-mismatched-quotes (error-mismatched-quotes), invalid-empty-css-declaration (error-empty-declaration-forms).
- runtime-legacy: css and css-space-in-attribute (scope-attribute-space), css-comments (syntax-comments-repeated and syntax-cdo-cdc-runtime cover the same reading), css-vars-escape (custom-property-escape), empty-style-block (syntax-empty-style-element), script-style-non-top-level (nested-style-markup), svg-with-style (scope-svg), attribute-null-classname-with-style and attribute-null-func-classnames-with-style (scope-class-value-changes).
- runtime-runes: component-css-props-falsy (custom-property-falsy), dynamic-component-css-props (custom-property-svelte-component), svelte-element-css-hash (scope-svelte-element-class-directive), svelte-element-custom-element-css-hash (scope-custom-element).
- hydration: head-css-no-class (analysis-svelte-head-runtime), svelte-head-dynamic-style (nested-style-svelte-element-head), css-props-hmr (custom-property-hmr).
- server-side-rendering: css and css-injected-options (injected-client), css-empty (output-external), css-injected-options-nested (injected-mixed-components), css-injected-options-minify and css-injected-unused-selector-comma-in-comment (injected-unused-selectors), option-scoped-class and select-value-scoped-class (scope-select-option).

Not ported:

- css custom-css-hash: n/a: it checks the scope class produced by a `cssHash` function, which is implementation-defined (Annex E).
- css directive-special-character: ported by 14-element-directives (class-css-special-character); the escape it uses is covered here by analysis-identifier-escapes-class-directive.
- The expected CSS text (`expected.css`) and the `hasGlobal` flag of the css samples: n/a: the text of the returned CSS and the fields of the CSS result are implementation-defined (Annex E). Their observable content (which elements each rule matches) is tested by the runtime tests above.
- runtime-runes svelte-meta-css-wrapper: n/a: `__svelte_meta` is a dev-only internal of the reference; its wrapper markup is covered by custom-property-wrapper.
- runtime-runes custom-element-injected-styles: 19-custom-elements (`ce.`).
- runtime-legacy attribute-null-* without style, transition-css-*, animation-css, inline-style-*: 02-markup, 13-transitions and 14-element-directives.
- compiler-errors multiple-styles, style-unclosed-eof; attribute-unique-style: 01-source-text and 14-element-directives.
