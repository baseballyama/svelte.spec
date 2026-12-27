# Facets of chapter 01 (source text and component structure)

This file maps each requirement of `spec/01-source-text` to its facets (CONTRIBUTING section 6.3, test262-style completeness) and to the tests that cover them, or says why a facet does not apply. It is maintained by hand together with the tests; `node tools/coverage.js --area 01-source` checks only that each requirement has a test.

## Facets that do not apply, by kind of requirement

- **Compile-time requirements** (syntax, early errors, warnings, mode determination, option validation): the result of a compilation does not depend on the target, so client/server/hydrate do not apply; the harness compiles compile-kind tests with `generate: 'client'` only. Dev/prod: none of these checks depend on `dev` (n/a unless noted). Dynamic updates: n/a (nothing runs). experimental.async: n/a except for the top-level await requirements, which have tests with and without it. Runes/legacy: n/a unless the requirement depends on the mode, in which case both modes are tested (noted below).
- **Error codes** are asserted by `compile-error` tests; the harness checks the code only at the diagnostic level and above, and only rejection at the language level.
- **Option values that the harness sets itself**: `generate`, `filename` and `dev` (the harness coerces `dev` to a Boolean), so invalid values of these options cannot be tested (n/a). Module compilations receive only `experimental` and `rootDir` from a test's `compileOptions` (tests/harness/compile.js), so requirements about other compile options in a module compilation (component-only and removed option names are ignored; `runes` has no effect) cannot be tested by the harness (n/a, harness limitation; the reference behavior was checked by hand: `compileModule` accepts `css: true`, `legacy: true`, `loopGuardTimeout` without error or warning and stays in runes mode with `runes: false`, and rejects `dev: 'yes'` with `options_invalid_value`).
- **Once-per-process option warnings** (`options_deprecated_*`, `options_removed_*`): one test per code; asserting them in several tests would depend on test order (Annex E).
- **Instance exports**: server rendering exposes no instance, so tests of instance exports run in client and hydrate modes only.

## Requirements

### source.bom.leading

- basic (before markup, all modes): bom-leading-ignored
- before a TypeScript instance script ([TS] unaffected): bom-before-typescript-script
- boundary, two U+FEFF: bom-only-first-removed
- module source text: n/a (no observable effect, NOTE of sec-source-preprocessing)
- Tests: `bom-before-typescript-script`, `bom-leading-ignored`, `bom-only-first-removed`

### source.bom.not-elsewhere

- inside text: bom-not-elsewhere; second code point of the source: bom-only-first-removed
- Tests: `bom-not-elsewhere`, `bom-only-first-removed`

### source.trailing-whitespace

- empty and white-space-only component: structure-empty-component, structure-whitespace-only-component
- U+00A0 and U+3000 after elements: trailing-no-break-space-ignored
- U+3000, U+2028, U+2029 directly after text: trailing-line-terminators-ignored
- Tests: `structure-empty-component`, `structure-whitespace-only-component`, `trailing-line-terminators-ignored`, `trailing-no-break-space-ignored`

### source.ts.lang-attribute

- double, single, unquoted: ts-lang-double-quotes, ts-lang-single-quotes, ts-lang-unquoted
- on the module script: ts-lang-module-script; template expressions: ts-template-expression
- after another quoted attribute containing ">": ts-lang-after-generics
- after an HTML comment (search continues past comments; Annex G gap at 1-parse/index.js:96): ts-after-html-comment
- after a style element with lang (style does not match R): ts-style-lang-before-script
- after a leading U+FEFF: bom-before-typescript-script
- Tests: `bom-before-typescript-script`, `ts-after-html-comment`, `ts-lang-after-generics`, `ts-lang-double-quotes`, `ts-lang-module-script`, `ts-lang-single-quotes`, `ts-lang-unquoted`, `ts-style-lang-before-script`, `ts-template-expression`

### source.ts.other-values

- lang values: ts-lang-typescript-rejected, ts-lang-uppercase-value-rejected, ts-lang-mismatched-quotes
- each TypeScript construct without [TS] (ported from compiler-errors/ts-annotation-no-lang-*): ts-no-lang-as-expression, ts-no-lang-as-in-attribute, ts-no-lang-arrow-parameter-annotation, ts-no-lang-const-tag-annotation, ts-no-lang-declaration-tag-annotation, ts-no-lang-generic-snippet, ts-no-lang-nested-as, ts-no-lang-non-null, ts-no-lang-satisfies, ts-no-lang-script-annotation, ts-no-lang-type-arguments, ts-each-annotation-without-lang, ts-template-expression-without-lang
- errors that are not TypeScript keep their code (ported from ts-no-false-hint-*): ts-no-lang-broken-ternary, ts-no-lang-paren-colon, ts-no-lang-object-colon (expected_token), ts-each-invalid-annotation-without-lang
- Tests: `ts-each-annotation-without-lang`, `ts-each-invalid-annotation-without-lang`, `ts-lang-character-reference`, `ts-lang-mismatched-quotes`, `ts-lang-typescript-rejected`, `ts-lang-uppercase-value-rejected`, `ts-no-lang-arrow-parameter-annotation`, `ts-no-lang-as-expression`, `ts-no-lang-as-in-attribute`, `ts-no-lang-broken-ternary`, `ts-no-lang-const-tag-annotation`, `ts-no-lang-declaration-tag-annotation`, `ts-no-lang-generic-snippet`, `ts-no-lang-nested-as`, `ts-no-lang-non-null`, `ts-no-lang-object-colon`, `ts-no-lang-paren-colon`, `ts-no-lang-satisfies`, `ts-no-lang-script-annotation`, `ts-no-lang-type-arguments`, `ts-template-expression-without-lang`

### source.ts.first-match

- Tests: `ts-first-match-decides`

### source.ts.comment

- Tests: `ts-after-html-comment`, `ts-in-html-comment-ignored`

### source.ts.raw-text

- string literal, nested script, data-lang: ts-raw-text-string-literal, ts-raw-text-nested-script, ts-raw-text-data-lang
- character reference in the value (decoded attribute is "ts", raw text is not): ts-lang-character-reference
- Tests: `ts-lang-character-reference`, `ts-raw-text-data-lang`, `ts-raw-text-nested-script`, `ts-raw-text-string-literal`

### source.ts.no-space-after-equals

- Tests: `ts-lang-space-after-equals`

### source.ts.case-sensitive

- Tests: `ts-uppercase-script-tag`

### source.structure.nested-script

- in a block, in svelte:head, not counted: nested-script-in-block, nested-script-in-svelte-head, nested-script-not-counted
- attributes not checked as script attributes: nested-script-attributes-not-checked
- rendered as an element with raw text (all modes; ported from runtime-legacy/script-style-non-top-level): nested-script-style-render-as-elements
- Tests: `nested-script-attributes-not-checked`, `nested-script-in-block`, `nested-script-in-svelte-head`, `nested-script-not-counted`, `nested-script-style-render-as-elements`, `structure-any-order`

### source.structure.nested-style

- not counted: nested-style-not-counted; rendered (all modes): nested-script-style-render-as-elements
- Tests: `nested-script-style-render-as-elements`, `nested-style-not-counted`

### source.structure.case-sensitive

- Tests: `uppercase-script-is-element`

### source.static-attribute.value-quotes

- Tests: `script-context-mismatched-quotes`, `script-context-module-unquoted`

### source.script.static-attributes

- Tests: `script-context-character-reference`, `script-spread-unknown-attribute`, `script-static-attribute-not-evaluated`

### source.script.end-tag

- in a string literal: script-end-tag-in-string; in a comment (runtime, all modes): script-end-tag-in-comment
- white space before >: script-end-tag-with-whitespace; uppercase </SCRIPT> does not end it: script-uppercase-end-tag
- Tests: `script-end-tag-in-comment`, `script-end-tag-in-string`, `script-end-tag-with-whitespace`, `script-uppercase-end-tag`

### source.script.self-closing

- Tests: `script-self-closing`

### source.script.unclosed

- Tests: `script-unclosed`

### source.script.eof

- Tests: `script-eof-after-start-tag`, `script-start-tag-eof`

### source.script.js-parse-error

- Tests: `script-js-parse-error`, `script-strict-mode`

### source.static-attribute.quote

- Tests: `script-attribute-quote-after-name`

### source.static-attribute.missing-value

- Tests: `script-attribute-missing-value`, `script-attribute-space-after-equals`, `style-attribute-missing-value`

### source.static-attribute.space-before-equals

- Tests: `script-attribute-space-before-equals`

### source.static-attribute.eof

- Tests: `script-start-tag-eof`, `style-start-tag-eof`

### source.style.self-closing

- Tests: `style-self-closing`

### source.style.unclosed

- Tests: `style-unclosed`

### source.style.unclosed-invalid-content

- Tests: `style-unclosed-invalid-content`

### source.style.eof

- Tests: `style-start-tag-eof`

### source.style.end-tag-gt

- Tests: `style-end-tag-with-whitespace`, `style-end-tag-without-gt`, `style-end-tag-without-gt-followed-by-text`

### source.style.attributes

- Tests: `style-attributes-not-validated`

### source.script.duplicate

- Tests: `script-duplicate-context-and-module`, `script-duplicate-instance`, `script-duplicate-module`, `script-instance-and-module`

### source.style.duplicate

- Tests: `style-duplicate`

### source.script.reserved-attribute

- Tests: `script-reserved-attribute-client`, `script-reserved-attribute-default`, `script-reserved-attribute-server`, `script-reserved-attribute-test`, `script-reserved-attribute-worker`

### source.script.module-value

- Tests: `script-module-attribute-empty-value`, `script-module-attribute-value`

### source.script.context-value

- boolean, invalid value, case: script-context-boolean, script-context-invalid-value, script-context-value-case-sensitive
- accepted spellings: script-context-character-reference, script-context-mismatched-quotes, script-context-module-unquoted
- Tests: `script-context-boolean`, `script-context-character-reference`, `script-context-invalid-value`, `script-context-mismatched-quotes`, `script-context-module-unquoted`, `script-context-value-case-sensitive`

### source.static-attribute.duplicate

- Tests: `script-attribute-duplicate`, `style-attribute-duplicate`

### source.script.attribute-check-order

- one test per pair of checks: script-attribute-order-context-first, script-attribute-order-reserved-first, script-attribute-order-module-first. The requirement has *Level: reference.* (which error is reported for several error conditions is implementation-defined below that level, sec-conformance-compiler and Annex E), so the tests set level: 'reference'; each single check has its own tests at the default level (source.script.reserved-attribute, source.script.module-value, source.script.context-value)
- Tests: `script-attribute-order-context-first`, `script-attribute-order-module-first`, `script-attribute-order-reserved-first`

### source.script.unknown-attribute

- one unknown, several (one warning each), spread-like name: script-unknown-attribute, script-unknown-attribute-each, script-spread-unknown-attribute
- near miss, the four known names: script-known-attributes-no-warning
- svelte-ignore does not apply: see source.script.svelte-ignore-parse
- Tests: `script-known-attributes-no-warning`, `script-spread-unknown-attribute`, `script-unknown-attribute`, `script-unknown-attribute-each`

### source.script.context-deprecated

- runes: script-context-module-runes-warning; legacy (no warning): script-context-module-legacy-no-warning
- Tests: `script-context-module-legacy-no-warning`, `script-context-module-runes-warning`

### source.script.svelte-ignore

- Tests: `script-svelte-ignore`, `script-svelte-ignore-module`, `script-svelte-ignore-not-present`

### source.script.svelte-ignore-scope

- Tests: `script-svelte-ignore-adjacent-style`, `script-svelte-ignore-blocked-by-element`, `script-svelte-ignore-blocked-by-text`, `script-svelte-ignore-nearest-comment`, `script-svelte-ignore-through-style`

### source.script.svelte-ignore-parse

- Tests: `script-svelte-ignore-parse-warning`

### source.script.generics

- Tests: `script-generics-uninterpreted`, `script-known-attributes-no-warning`

### source.module-script.once

- Tests: `module-script-once-instance-script-per-instance`

### source.instance-script.per-instance

- Tests: `instance-exports-per-instance`, `instance-script-before-template`, `module-script-once-instance-script-per-instance`

### source.module-script.scope

- Tests: `module-script-once-instance-script-per-instance`, `module-script-runes-in-function`, `structure-any-order`

### source.script.module-goal

- import.meta in script and template: script-import-meta; strict mode (with): script-strict-mode
- Tests: `script-import-meta`, `script-strict-mode`

### source.script.export-undeclared

- Tests: `interface-instance-exports`

### source.import.internal-forbidden

- instance and module script: import-svelte-internal-runes, import-svelte-internal-module-script
- boundaries of the prefix: import-svelte-internal-bare, import-svelte-internal-prefix
- near misses, not an import declaration: import-svelte-internal-dynamic-ok, import-svelte-internal-export-from-ok
- legacy mode: see source.import.internal-legacy; Svelte modules: see source.module.internal-import
- Tests: `import-svelte-internal-bare`, `import-svelte-internal-dynamic-ok`, `import-svelte-internal-export-from-ok`, `import-svelte-internal-module-script`, `import-svelte-internal-prefix`, `import-svelte-internal-runes`

### source.import.internal-legacy

- Tests: `import-svelte-internal-legacy`

### source.import.before-after-update

- beforeUpdate, afterUpdate under another name, both together: import-before-update-runes, import-after-update-alias-runes, import-before-update-both-runes
- module script of a runes component: import-before-update-module-script-runes
- near misses: legacy (import-before-update-legacy), namespace import (import-svelte-namespace-ok), string-literal name with runtime error (import-before-update-string-name), other module specifier (import-before-update-other-module-ok)
- Tests: `import-after-update-alias-runes`, `import-before-update-both-runes`, `import-before-update-legacy`, `import-before-update-module-script-runes`, `import-before-update-other-module-ok`, `import-before-update-runes`, `import-before-update-string-name`, `import-svelte-namespace-ok`

### source.export.default-declaration

- expression, anonymous function, anonymous class, module script: export-default-instance, export-default-function-instance, export-default-class-instance, export-default-module
- Tests: `export-default-class-instance`, `export-default-function-instance`, `export-default-instance`, `export-default-module`

### source.export.default-specifier

- instance, module, string name, with from clause, shorthand { default } from: export-as-default-instance, export-as-default-module, export-as-default-string-name, export-as-default-reexport, export-default-reexport-shorthand
- Tests: `export-as-default-instance`, `export-as-default-module`, `export-as-default-reexport`, `export-as-default-string-name`, `export-default-reexport-shorthand`

### source.export.star-as-default

- module script: export-star-as-default (expected failure of the reference, sec-annex-f-star-as-default)
- instance script: export-star-as-default-instance (expected failure of the reference, sec-annex-f-star-as-default)
- runes/legacy: n/a (the rule does not depend on the mode)
- Tests: `export-star-as-default`, `export-star-as-default-instance`

### source.export.let-runes

- runes (plain value, $state never reassigned): export-let-runes, export-let-state-runes
- near misses: legacy (export-let-legacy), module script in runes mode (export-let-module-script-runes)
- n/a: export let of a derived or of a reassigned state also meets derived_invalid_export / state_invalid_export; which code is reported is implementation-defined (sec-conformance), so the svelte sample compiler-errors/runes-export-let-derived is not ported
- Tests: `export-let-legacy`, `export-let-module-script-runes`, `export-let-runes`, `export-let-state-runes`, `91-legacy/export-let-runes` (other area)

### source.export.derived

- instance and module declarations, $derived.by: export-derived-instance-declaration, export-derived-module-declaration, export-derived-by-module-declaration
- near miss, instance specifier is allowed (runtime): export-derived-instance-specifier
- Tests: `export-derived-by-module-declaration`, `export-derived-instance-declaration`, `export-derived-instance-specifier`, `export-derived-module-declaration`

### source.export.derived-module-specifier

- Tests: `export-derived-module-reexport-same-name`, `export-derived-module-specifier`

### source.export.state-reassigned

- instance ($state, $state.raw), module declaration: export-state-reassigned-instance-declaration, export-state-raw-reassigned-instance, export-state-reassigned-module-declaration
- reassigned in another part of the component (instance script): export-state-reassigned-in-instance-script
- Tests: `export-state-raw-reassigned-instance`, `export-state-reassigned-in-instance-script`, `export-state-reassigned-instance-declaration`, `export-state-reassigned-module-declaration`

### source.export.state-module-specifier

- reassigned in a function, by an update expression, in the template: export-state-reassigned-module-specifier, export-state-update-expression-module, export-state-reassigned-in-template
- Tests: `export-state-module-reexport-same-name`, `export-state-reassigned-in-template`, `export-state-reassigned-module-specifier`, `export-state-update-expression-module`

### source.export.reexport-not-local

- Tests: `export-derived-module-reexport-same-name`, `export-state-module-reexport-same-name`, `module-derived-reexport-same-name`

### source.export.state-not-reassigned

- Tests: `export-state-mutated-module`

### source.export.undefined

- Tests: `export-undefined-module`, `export-undefined-module-instance-binding`

### source.export.snippet

- Tests: `export-snippet-module`, `export-snippet-module-runtime`, `export-snippet-not-top-level`, `export-snippet-references-instance`

### source.tla.instance-experimental

- top level, inside a block, legacy without the option: tla-instance-without-async, tla-instance-in-block, tla-instance-legacy-without-async
- for await in a component with no runes option (legacy by mode.for-await): tla-for-await-default-mode (expected failure of the reference, sec-annex-f-for-await)
- near miss, inside a function: tla-in-function-ok, tla-for-await-in-function
- Tests: `tla-for-await-default-mode`, `tla-for-await-in-function`, `tla-in-function-ok`, `tla-instance-in-block`, `tla-instance-legacy-without-async`, `tla-instance-without-async`

### source.tla.instance-legacy

- await with runes: false: tla-instance-legacy; without the option the other rule applies: tla-instance-legacy-without-async
- for await with runes: false: tla-for-await-instance-legacy; for await with no runes option (legacy by mode.for-await): tla-for-await-default-mode-async (both expected failures of the reference, sec-annex-f-for-await)
- await in the template: n/a here (async.enable.runes-only, 08-async); mode-await-template-attribute-legacy shows it with runes: false
- Tests: `tla-for-await-default-mode-async`, `tla-for-await-instance-legacy`, `tla-instance-legacy`, `tla-instance-legacy-without-async`

### source.tla.instance-allowed

- Tests: `tla-instance-async`

### source.tla.for-await

- runes without the option: tla-for-await-instance (expected failure, sec-annex-f-for-await)
- no runes option (legacy mode), without and with the option: tla-for-await-default-mode, tla-for-await-default-mode-async (expected failures, same defect)
- runes: false with the option: tla-for-await-instance-legacy (fails, same defect)
- near misses, accepted without the option: inside a function (runes, runtime): tla-for-await-in-function; top level of the module script (runtime): tla-for-await-module-script
- Tests: `tla-for-await-default-mode`, `tla-for-await-default-mode-async`, `tla-for-await-in-function`, `tla-for-await-instance`, `tla-for-await-instance-legacy`, `tla-for-await-module-script`

### source.tla.module-script

- await (compile, runtime), for await (runtime): tla-module-script, tla-module-script-runtime, tla-for-await-module-script
- Tests: `tla-for-await-module-script`, `tla-module-script`, `tla-module-script-runtime`

### source.export.instance-var

- Tests: `export-var-runes-accepted`

### source.export.instance-reexport

- Tests: `export-reexport-instance-accepted`

### source.interface.default-export

- the default export mounts and renders (all modes): interface-named-exports
- same value for every import (direct, namespace, re-exported through two other modules): interface-default-export-same-value
- Tests: `interface-default-export-same-value`, `interface-named-exports`

### source.interface.named-exports

- live bindings, re-export, no module script: interface-named-exports; snippet export: export-snippet-module-runtime
- module binding shadowed by an instance binding with the same name: interface-module-export-not-instance-binding
- Tests: `export-snippet-module-runtime`, `interface-module-export-not-instance-binding`, `interface-named-exports`

### source.interface.module-exports-not-instance

- not an own property of the instance exports object (the prototype is implementation-defined): interface-module-exports-not-instance; server: n/a (no instance)
- Tests: `interface-module-exports-not-instance`

### source.interface.instance-export-value

- current value of state, derived, module binding: interface-instance-exports, export-derived-instance-specifier
- read in a reactive context of another component (dependency): instance-exports-reactive-read, instance-exports-assign-from-parent
- server: n/a (no instance)
- Tests: `export-derived-instance-specifier`, `instance-exports-assign-from-parent`, `instance-exports-reactive-read`, `interface-instance-exports`

### source.interface.instance-export-functions

- declarations, const, class: interface-instance-exports
- renaming specifiers, arrow and function expressions (ported from runtime-runes exports-1, exports-2): instance-exports-specifier-functions, instance-exports-declared-functions
- per instance: instance-exports-per-instance
- Tests: `instance-exports-declared-functions`, `instance-exports-per-instance`, `instance-exports-specifier-functions`, `interface-instance-exports`, `interface-module-exports-not-instance`

### source.interface.instance-export-assign-state

- direct assignment: interface-instance-exports; from a parent through bind:this (ported from exports-4): instance-exports-assign-from-parent
- value made deeply reactive: instance-exports-assign-deep-proxy
- Tests: `instance-exports-assign-deep-proxy`, `instance-exports-assign-from-parent`, `interface-instance-exports`

### source.interface.instance-export-module-binding

- Tests: `interface-instance-exports`

### options.element.unclosed

- Tests: `options-unclosed`, `options-unclosed-with-content`

### options.element.eof

- Tests: `options-start-tag-eof`

### options.element.duplicate

- Tests: `options-duplicate`

### options.element.placement

- Tests: `options-after-markup`, `options-inside-block`, `options-inside-element`, `options-inside-svelte-head`

### options.element.content

- Tests: `options-content-comment`, `options-content-text`, `options-content-whitespace`, `options-empty-with-end-tag`

### options.element.attribute-kind

- Tests: `options-attachment`, `options-directive`, `options-spread-attribute`

### options.element.unknown-attribute

- Tests: `options-js-comment-between-attributes`, `options-unknown-attribute`

### options.element.tag

- Tests: `options-tag-deprecated`

### options.element.boolean

- each attribute name: options-runes-*, options-accessors-non-boolean, options-immutable-non-boolean, options-preserve-whitespace-non-boolean
- values: identifier, mixed, string "x", string "true" (options-accessors-string-true), empty string (options-runes-empty-string), number literal (options-runes-number)
- near miss, quoted expression: options-runes-quoted-expression
- parentheses around the literal: options-runes-parenthesized, options-runes-parenthesized-number (still not a Boolean)
- Tests: `options-accessors-non-boolean`, `options-accessors-string-true`, `options-immutable-non-boolean`, `options-preserve-whitespace-non-boolean`, `options-runes-empty-string`, `options-runes-identifier`, `options-runes-mixed-value`, `options-runes-number`, `options-runes-quoted-expression`, `options-runes-string`

### options.element.namespace-value

- invalid string, boolean, identifier, case, XHTML URI, misspelled SVG URI: options-namespace-invalid, options-namespace-boolean, options-namespace-identifier, options-namespace-uppercase, options-namespace-xhtml-uri, options-namespace-svg-uri-typo
- accepted: options-namespace-expression, options-namespace-mathml-uri, options-namespace-mathml-uri-runtime
- accepted in parentheses: options-namespace-parenthesized
- Tests: `options-namespace-boolean`, `options-namespace-expression`, `options-namespace-identifier`, `options-namespace-invalid`, `options-namespace-mathml-regular-element`, `options-namespace-mathml-uri`, `options-namespace-mathml-uri-runtime`, `options-namespace-svg-uri-typo`, `options-namespace-uppercase`, `options-namespace-xhtml-uri`

### options.element.css-value

- boolean, "external": options-css-boolean, options-css-external-rejected; accepted expression: options-css-injected-expression
- accepted in parentheses: options-css-parenthesized
- Tests: `options-css-boolean`, `options-css-external-rejected`, `options-css-injected-expression`

### options.element.custom-renderer-value

- Tests: `options-custom-renderer-boolean`, `options-custom-renderer-identifier`, `22-custom-renderers/attribute-boolean-rejected` (other area), `22-custom-renderers/attribute-concatenation-rejected` (other area), `22-custom-renderers/attribute-expression-rejected` (other area), `22-custom-renderers/attribute-string-literal-expression` (other area)
- literal in parentheses: options-custom-renderer-parenthesized, options-custom-renderer-parenthesized-null

### options.element.custom-renderer-disabled

- Tests: `options-custom-renderer-disabled`, `options-custom-renderer-empty-string`, `options-custom-renderer-enabled`, `22-custom-renderers/attribute-null-without-option` (other area), `22-custom-renderers/attribute-without-option` (other area)

### options.element.check-order

- attribute before content, value before content, kind before name, name before kind: options-check-order-attribute-before-content, options-check-order-value-before-content, options-check-order-directive-first, options-check-order-unknown-first, options-unknown-attribute-before-invalid. The requirement has *Level: reference.* (Annex E), so the tests set level: 'reference'
- Tests: `options-check-order-attribute-before-content`, `options-check-order-directive-first`, `options-check-order-unknown-first`, `options-check-order-value-before-content`, `options-unknown-attribute-before-invalid`

### options.element.accessors-runes

- true, false, legacy (no warning): options-accessors-runes, options-accessors-false-runes, options-accessors-legacy
- Tests: `options-accessors-false-runes`, `options-accessors-legacy`, `options-accessors-runes`

### options.element.immutable-runes

- true, false, legacy (no warning): options-immutable-runes, options-immutable-false-runes, options-immutable-legacy
- Tests: `options-immutable-false-runes`, `options-immutable-legacy`, `options-immutable-runes`

### options.element.missing-custom-element

- Tests: `compile-options-custom-element-function`, `compile-options-custom-element-function-false`, `options-custom-element-missing-option`, `options-custom-element-null-missing-option`, `options-custom-element-with-option`

### options.element.no-output

- Tests: `options-element-renders-nothing`

### options.element.namespace-uri

- SVG URI (runtime): options-namespace-svg-uri; MathML URI: options-namespace-mathml-uri (compile), options-namespace-mathml-uri-runtime (same namespace as "mathml"; Annex G gap at read/options.js:179)
- client only for MathML: the reference creates a MathML svelte:element in the SVG namespace (defect specified by svelte-element.ns.mathml), so the test compares the two spellings instead of asserting MathML
- Tests: `options-namespace-mathml-regular-element`, `options-namespace-mathml-uri`, `options-namespace-mathml-uri-runtime`, `options-namespace-svg-uri`, `options-namespace-svg-uri-typo`

### options.ce.boolean

- Tests: `options-ce-boolean`

### options.ce.non-object

- string literal and number in braces: options-ce-string-expression, options-ce-number-expression
- Tests: `options-ce-number-expression`, `options-ce-string-expression`
- quoted value that starts with an expression tag: options-ce-expression-then-text

### options.ce.object-shape

- spread, computed string key, computed identifier key, string key: options-ce-spread, options-ce-computed-key, options-ce-computed-identifier-key, options-ce-string-key
- near miss, method: options-ce-method-accepted
- Tests: `options-ce-computed-identifier-key`, `options-ce-computed-key`, `options-ce-method-accepted`, `options-ce-spread`, `options-ce-string-key`

### options.ce.null

- {null} and "{null}", with and without the compile option: options-custom-element-with-option, options-custom-element-null-missing-option, options-ce-quoted-null
- Tests: `options-ce-quoted-null`, `options-custom-element-null-missing-option`, `options-custom-element-with-option`

### options.ce.tagname

- invalid: no hyphen, digit first, uppercase first and after the hyphen, identifier tag, number tag, text "null": options-ce-tagname-no-hyphen, options-ce-tagname-digit-start, options-ce-tagname-uppercase, options-ce-tagname-uppercase-after-hyphen, options-ce-tag-identifier, options-ce-tag-number, options-ce-tagname-text-null
- valid boundaries: trailing hyphen, non-ASCII, astral, digits/./_: options-ce-tagname-trailing-hyphen, options-ce-unicode-name, options-ce-tagname-emoji, options-ce-tagname-other-chars
- Tests: `options-ce-tag-identifier`, `options-ce-tag-number`, `options-ce-tagname-digit-start`, `options-ce-tagname-emoji`, `options-ce-tagname-no-hyphen`, `options-ce-tagname-other-chars`, `options-ce-tagname-text-null`, `options-ce-tagname-trailing-hyphen`, `options-ce-tagname-uppercase`, `options-ce-tagname-uppercase-after-hyphen`, `options-ce-unicode-name`

### options.ce.tagname-text-with-expression

- Tests: `options-ce-tagname-with-expression`

### options.ce.reserved

- one test per reserved name (8), and in the tag property: options-ce-reserved (font-face), options-ce-reserved-annotation-xml, options-ce-reserved-color-profile, options-ce-reserved-font-face-src, options-ce-reserved-font-face-uri, options-ce-reserved-font-face-format, options-ce-reserved-font-face-name, options-ce-reserved-missing-glyph, options-ce-reserved-object-tag
- Tests: `options-ce-reserved`, `options-ce-reserved-annotation-xml`, `options-ce-reserved-color-profile`, `options-ce-reserved-font-face-format`, `options-ce-reserved-font-face-name`, `options-ce-reserved-font-face-src`, `options-ce-reserved-font-face-uri`, `options-ce-reserved-missing-glyph`, `options-ce-reserved-object-tag`

### options.ce.props

- props not an object (literal, shorthand identifier): options-ce-props-not-object, options-ce-props-shorthand
- entry: computed (string, identifier), string key, spread, value not an object: options-ce-props-computed-key, options-ce-props-computed-identifier-key, options-ce-props-string-key, options-ce-props-spread, options-ce-props-entry-not-object (Annex G gap at read/options.js:110)
- inner: computed (string, identifier), string key, spread, non-literal value, unknown key: options-ce-props-inner-computed-key, options-ce-props-inner-computed-identifier-key, options-ce-props-inner-string-key, options-ce-props-inner-spread, options-ce-props-inner-non-literal, options-ce-props-unknown-key
- values: type not in the list, lowercase type, reflect not Boolean, attribute not a string: options-ce-props-type, options-ce-props-type-lowercase, options-ce-props-reflect, options-ce-props-attribute
- accepted: empty props, every type name: options-ce-props-empty, options-ce-props-all-types, options-ce-valid-object
- Tests: `options-ce-props-all-types`, `options-ce-props-attribute`, `options-ce-props-computed-identifier-key`, `options-ce-props-computed-key`, `options-ce-props-empty`, `options-ce-props-entry-not-object`, `options-ce-props-inner-computed-identifier-key`, `options-ce-props-inner-computed-key`, `options-ce-props-inner-non-literal`, `options-ce-props-inner-spread`, `options-ce-props-inner-string-key`, `options-ce-props-not-object`, `options-ce-props-reflect`, `options-ce-props-shorthand`, `options-ce-props-spread`, `options-ce-props-string-key`, `options-ce-props-type`, `options-ce-props-type-lowercase`, `options-ce-props-unknown-key`

### options.ce.shadow

- invalid string, identifier: options-ce-shadow, options-ce-shadow-identifier; accepted "none": options-ce-shadow-open-none; object: options-ce-valid-object
- Tests: `options-ce-shadow`, `options-ce-shadow-identifier`, `options-ce-shadow-open-none`

### options.ce.empty-tag

- Tests: `options-ce-empty-tag`, `options-ce-empty-tag-object`

### options.ce.valid-object

- Tests: `options-ce-method-accepted`, `options-ce-props-all-types`, `options-ce-props-empty`, `options-ce-shadow-open-none`, `options-ce-valid-object`
- parentheses around the object and the values: options-ce-parenthesized-values
- getters and setters with an identifier key: options-ce-getter-accepted
- a key written twice, the first counts: options-ce-duplicate-key-first, options-ce-duplicate-key-first-invalid

### options.compile.unrecognised

- Tests: `compile-options-unrecognised`, `compile-options-unrecognised-compatibility`, `compile-options-unrecognised-experimental`, `module-options-unrecognised-experimental`
- inside compatibility in a module compilation (accepted): module-options-compatibility-unvalidated

### options.compile.invalid-value

- one test per option with a non-accepted value (see the list); null is not accepted where undefined is: compile-options-invalid-experimental-null, compile-options-invalid-compatibility-null; near miss, undefined values take the default: compile-options-null-values
- module compilations (the harness forwards experimental and rootDir): module-options-invalid-experimental-async, module-options-invalid-custom-renderer-relative, module-options-invalid-root-dir
- n/a: dev, generate, filename (set by the harness); module compilations with other options (not forwarded by the harness, see above)
- Tests: `compile-options-component-api-4`, `compile-options-invalid-accessors`, `compile-options-invalid-compatibility-not-object`, `compile-options-invalid-compatibility-null`, `compile-options-invalid-component-api`, `compile-options-invalid-css-hash`, `compile-options-invalid-css-output-filename`, `compile-options-invalid-custom-element`, `compile-options-invalid-discloseversion`, `compile-options-invalid-experimental-array`, `compile-options-invalid-experimental-async`, `compile-options-invalid-experimental-not-object`, `compile-options-invalid-experimental-null`, `compile-options-invalid-fragments`, `compile-options-invalid-hmr`, `compile-options-invalid-immutable`, `compile-options-invalid-modern-ast`, `compile-options-invalid-name`, `compile-options-invalid-namespace-other`, `compile-options-invalid-namespace-uri`, `compile-options-invalid-output-filename`, `compile-options-invalid-preserve-comments`, `compile-options-invalid-preserve-whitespace`, `compile-options-invalid-root-dir`, `compile-options-invalid-warning-filter`, `compile-options-null-values`, `module-options-invalid-custom-renderer-relative`, `module-options-invalid-experimental-async`, `module-options-invalid-root-dir`

### options.compile.css-value

- Tests: `compile-options-invalid-css-false`, `compile-options-invalid-css-none`, `compile-options-invalid-css-other`, `compile-options-invalid-css-true`

### options.compile.css-unused

- Tests: `compile-options-css-function-not-called`, `compile-options-css-unused-other`, `compile-options-css-unused-true`

### options.compile.css-function

- Tests: `compile-options-css-function`, `compile-options-css-function-invalid`, `compile-options-css-function-not-called`

### options.compile.custom-element-function

- Tests: `compile-options-custom-element-function-filename`, `compile-options-custom-element-function-invalid`, `compile-options-custom-element-function-invalid-with-element`

### options.compile.custom-renderer-value

- component and module compilation: compile-options-custom-renderer-relative, module-options-invalid-custom-renderer-relative
- Tests: `compile-options-custom-renderer-invalid`, `compile-options-custom-renderer-relative`, `module-options-invalid-custom-renderer-relative`, `22-custom-renderers/option-false-rejected` (other area), `22-custom-renderers/option-relative-path-in-function` (other area), `22-custom-renderers/option-relative-path-rejected` (other area)

### options.compile.custom-renderer-function

- Tests: `compile-options-custom-renderer-function-overridden`, `compile-options-custom-renderer-function-undefined`

### options.compile.removed

- one test per option; module compilations: n/a (harness), see above
- Tests: `compile-options-removed-errormode`, `compile-options-removed-format`, `compile-options-removed-legacy`, `compile-options-removed-sveltepath`, `compile-options-removed-tag`, `compile-options-removed-varsreport`

### options.compile.removed-warning

- one test per option; module compilations: n/a (harness), see above
- Tests: `compile-options-removed-enable-sourcemap`, `compile-options-removed-hydratable`, `compile-options-removed-loop-guard-timeout`

### options.compile.deprecated-warning

- Tests: `compile-options-deprecated-accessors`, `compile-options-deprecated-immutable`

### options.compile.warning-filter

- Tests: `compile-options-warning-filter`, `compile-options-warning-filter-keep`

### options.combine.element-wins

- Tests: `combine-runes-false-over-option`, `combine-runes-true-over-option`, `options-element-namespace-wins`, `options-preserve-whitespace-element-wins`

### options.combine.runes-false-wins

- Tests: `combine-runes-false-over-option`, `combine-runes-true-over-option`

### options.dev.diagnostics

- dev true and false: options-dev-inspect (client), options-dev-false-no-inspect
- Tests: `options-dev-false-no-inspect`, `options-dev-inspect`

### options.runes

- Tests: `mode-option-false`, `mode-option-function`, `mode-option-true`, `mode-runes-option-runtime`

### options.namespace

- svg by svelte:options, URI, compile option: options-namespace-svg, options-namespace-svg-uri, options-namespace-compile-option
- mathml, positively checked (a top-level regular element is in the MathML namespace, by name and by URI; client only, the other modes use the HTML parser): options-namespace-mathml-regular-element
- mathml for a top-level svelte:element (by URI and name, compile option): options-namespace-mathml-uri-runtime (client, plus server for the markup), options-namespace-compile-option-mathml. These check only that the element is not in the HTML namespace and that both spellings agree, because the reference creates such an element in the SVG namespace (a known defect specified and covered by 16-special-elements); that it is MathML is not checked here
- default html, element wins over compile option: options-namespace-default-html, options-element-namespace-wins
- Tests: `options-namespace-compile-option`, `options-namespace-compile-option-mathml`, `options-namespace-default-html`, `options-namespace-mathml-regular-element`, `options-namespace-mathml-uri-runtime`, `options-namespace-svg`, `options-namespace-svg-uri`

### options.css.injected

- Tests: `options-css-injected-compile-option`, `options-css-injected-element`

### options.css.external

- Tests: `options-css-external`

### options.preserve-comments

- Tests: `options-preserve-comments`, `options-preserve-comments-default`

### options.preserve-whitespace

- Tests: `options-preserve-whitespace`, `options-preserve-whitespace-default`, `options-preserve-whitespace-element`, `options-preserve-whitespace-element-wins`

### options.fragments

- static DOM and an update: options-fragments-tree; blocks with update, removal and re-insertion: options-fragments-tree-blocks
- Tests: `options-fragments-tree`, `options-fragments-tree-blocks`

### mode.option-true

- Tests: `mode-element-runes`, `mode-option-true`, `mode-runes-option-runtime`

### mode.option-false

- Tests: `mode-await-template-attribute-legacy`, `mode-element-runes-false`, `mode-option-false`, `mode-rune-typeof-legacy`

### mode.option-function

- Tests: `mode-option-function`, `mode-option-function-undefined`

### mode.option-function-element

- function that throws is not called: compile-options-runes-function-not-called
- Tests: `compile-options-runes-function-not-called`

### mode.default-legacy

- Tests: `mode-default-legacy`, `mode-option-function-undefined`

### mode.await-instance

- negative (selects runes, so export let is rejected): mode-await-instance
- positive (with experimental.async, no runes option and no rune, the component compiles; in legacy mode it would be legacy_await_invalid): tla-instance-async
- Tests: `mode-await-instance`, `tla-instance-async`

### mode.await-template

- expression tag, block expression, attribute (selects runes, so export let is rejected): mode-await-template, mode-await-template-block, mode-await-template-attribute
- positive (with experimental.async, no runes option and no rune, the component compiles): mode-await-template-attribute-accepted, mode-await-template-block-accepted
- contrast, the same source with runes: false is rejected: mode-await-template-attribute-legacy
- Tests: `mode-await-template`, `mode-await-template-attribute`, `mode-await-template-attribute-accepted`, `mode-await-template-attribute-legacy`, `mode-await-template-block`, `mode-await-template-block-accepted`

### mode.await-in-function

- arrow in the template: mode-await-in-function; class method in the instance script: mode-await-class-method
- Tests: `mode-await-class-method`, `mode-await-in-function`

### mode.await-module-script

- Tests: `mode-await-module-script`

### mode.for-await

- top level of the instance script, no runes option: tla-for-await-default-mode-async (legacy_await_invalid shows legacy mode; fails against the reference, which determines the mode correctly but does not reject for await, sec-annex-f-for-await), tla-for-await-default-mode
- inside a function, top level of the module script: tla-for-await-in-function, tla-for-await-module-script
- Tests: `tla-for-await-default-mode`, `tla-for-await-default-mode-async`, `tla-for-await-in-function`, `tla-for-await-module-script`

### mode.rune-reference

- in instance, module script, template, function: mode-rune-instance, mode-rune-module-script, mode-rune-template, mode-rune-in-function, module-script-runes-in-function (runtime)
- each rune name, used in a form that is valid in runes mode so that legacy_export_invalid is the only error condition: mode-rune-name-state, mode-rune-name-derived, mode-rune-name-effect, mode-rune-name-props, mode-rune-name-bindable, mode-rune-name-inspect, mode-rune-name-host (customElement: true)
- a reference that is not a call (typeof $host), alone so that rune_missing_parentheses is the only error condition: mode-rune-typeof; near miss, the same source with runes: false compiles: mode-rune-typeof-legacy
- a binding named after the rune but initialized by a rune call (step 5b): mode-rune-initialized-binding-not-candidate
- Tests: `mode-rune-in-function`, `mode-rune-initialized-binding-not-candidate`, `mode-rune-instance`, `mode-rune-module-script`, `mode-rune-name-bindable`, `mode-rune-name-derived`, `mode-rune-name-effect`, `mode-rune-name-host`, `mode-rune-name-inspect`, `mode-rune-name-props`, `mode-rune-name-state`, `mode-rune-template`, `mode-rune-typeof`, `mode-rune-typeof-legacy`, `module-script-runes-in-function`

### mode.shadowed

- Tests: `mode-shadowed-rune-name`

### mode.store-candidate

- instance store: mode-store-candidate; module-script store (step 2): mode-store-candidate-module-binding
- n/a, step 5a ($props initializer): the $props call itself is a free rune reference, so step 5a cannot change the mode of a component
- Tests: `mode-rune-initialized-binding-not-candidate`, `mode-store-candidate`, `mode-store-candidate-module-binding`

### mode.derived-store-import

- Tests: `mode-derived-store-import`

### mode.other-dollar-names

- Tests: `mode-other-dollar-names`

### mode.unmarked.declaration-tag

- Tests: `mode-forced-legacy-declaration-tag`, `mode-marked-export-let-declaration-tag`, `mode-marked-export-specifier-declaration-tag`, `mode-marked-label-declaration-tag`, `mode-marked-module-let-specifier-declaration-tag`, `mode-marked-props-declaration-tag`, `mode-marked-rest-props-declaration-tag`, `mode-unmarked-declaration-tag`, `mode-unmarked-export-var-declaration-tag`

### mode.runes.props-invalid

- Tests: `mode-legacy-props-ok`, `mode-runes-props-invalid`, `91-legacy/dollar-props-runes-invalid` (other area)

### mode.runes.rest-props-invalid

- Tests: `mode-legacy-props-ok`, `mode-runes-rest-props-invalid`, `91-legacy/rest-props-runes-invalid` (other area)

### mode.runes.reactive-statement

- Tests: `mode-runes-reactive-statement`, `91-legacy/reactive-runes-invalid` (other area)

### mode.runes.other-labels

- Tests: `mode-runes-labeled-statement-derived`, `mode-runes-other-label`, `mode-runes-other-label-runtime`

### mode.runes.nested-dollar-label

- Tests: `mode-runes-nested-dollar-label`

### source.module.javascript

- markup, undeclared export, strict mode: module-markup, module-export-undeclared, module-strict-mode
- Tests: `module-export-undeclared`, `module-markup`, `module-strict-mode`

### source.module.no-typescript

- Tests: `module-typescript`

### source.module.runes

- runtime: module-runes-runtime; names with declared bases: module-rune-names-with-declared-bases
- n/a: "whatever compile options are given" (the harness does not pass runes to module compilations; checked by hand)
- Tests: `module-rune-names-with-declared-bases`, `module-runes-runtime`

### source.module.top-level-await

- Tests: `module-top-level-await`

### source.module.default-export

- Tests: `module-default-export`, `module-default-export-runtime`, `module-export-default-state-not-reassigned`

### source.module.dollar-global

- Tests: `module-dollar-global`, `module-dollar-nested-declaration`

### source.module.labeled-dollar

- Tests: `module-labeled-dollar-statement`

### source.module.state-invalid-export

- declaration, specifier, default, update expression: module-state-invalid-export-declaration, module-state-invalid-export-specifier, module-state-invalid-export-default, module-state-update-expression
- Tests: `module-state-invalid-export-declaration`, `module-state-invalid-export-default`, `module-state-invalid-export-specifier`, `module-state-update-expression`

### source.module.derived-invalid-export

- Tests: `module-derived-invalid-export-declaration`, `module-derived-invalid-export-default`, `module-derived-invalid-export-specifier`, `module-derived-reexport-same-name`

### source.module.state-export-ok

- Tests: `module-export-default-state-not-reassigned`, `module-state-export-mutated`

### source.module.store-subscription

- variable, import, function declaration: module-store-subscription, module-store-subscription-import, module-store-subscription-function-declaration
- near misses: nested declaration, rune names with declared bases: module-dollar-nested-declaration, module-rune-name-with-declared-base, module-rune-names-with-declared-bases
- Tests: `module-dollar-nested-declaration`, `module-rune-name-with-declared-base`, `module-rune-names-with-declared-bases`, `module-store-subscription`, `module-store-subscription-function-declaration`, `module-store-subscription-import`

### source.module.dollar-dollar

- $, $$name: module-dollar-alone, module-dollar-dollar-name; near miss $$props: module-dollar-props-not-global-reference-invalid
- Tests: `module-dollar-alone`, `module-dollar-dollar-name`, `module-dollar-props-not-global-reference-invalid`

### source.module.internal-import

- Tests: `module-before-update-import`, `module-svelte-internal-import`

### source.module.evaluation

- Tests: `module-runes-runtime`, `module-state-shared`

### source.module.state-sharing

- Tests: `module-state-shared`

