# Facet checklist: 10-template-tags

One section per requirement of `spec/10-template-tags`. Each line is a facet (positive, boundary, negative, mode, interaction, dynamic update, algorithm branch) followed by the tests that cover it, or `n/a` with the reason. Test names are directories of this folder unless prefixed with another area. Tests marked (EF) are expected failures of the reference implementation (see `tests/adapters/reference.expected-failures.json`); (EF client) or (EF server) means only that mode is. Tests marked (DC) fail against the reference and are defect candidates that are not yet in the expected-failures file (see the report of the chapter).

Mode conventions: runtime tests run in client, server and hydrate unless restricted (the restriction and its reason are stated in the test's description); a component without runes syntax and without `runes` is compiled in legacy mode. Compile kinds compile for the client only, so server and hydrate are n/a for every syntax error, early error and warning. Parsing does not depend on the mode except for the white space rules (`render.special.opening-whitespace`, `snippet.opening-whitespace`), so a syntax error is tested once, in the default mode. Development mode changes the runtime of this chapter only where a requirement says so (`snippet.value.*`, `snippet.params.defaults-tdz`, `render.nullish`, `snippet.raw.single-element`, `html-tag.hydrate.warning`, `const.forward-reference-runes`, `debug.log.uncloneable`); elsewhere `*-dev` tests check that the requirement also holds in development mode. `experimental.async` is relevant only to `decl.await.*`, `snippet.props.const-reference-async`, `html-tag.only-child` (asynchronous expressions) and the interactions listed below; the remaining runtime tests run without it.

## Special tags ([[sec-special-tags]])

### render.special.unknown-tag
- unknown name: special-unknown-tag
- white space after `@`: special-unknown-tag-space
- wrong case (`{@HTML x}`): special-unknown-tag-uppercase
- `{@attach}` in a fragment: special-attach-in-fragment
- near miss (every tag name accepted): html-tag-syntax, render-syntax-forms, const-syntax, debug-syntax

### render.special.name-whitespace
- `@html` without anything (`{@html}`): special-html-no-whitespace
- `@html` glued to its expression (`{@htmlfoo}`): special-html-glued-name
- `@render(`: special-render-no-whitespace
- `@const` glued (`{@constx = 1}`): special-const-no-whitespace
- `@debug` needs no white space (must not trigger): debug-no-arguments (`{@debugx}`)

### render.special.opening-whitespace
- render tag, legacy and runes: special-render-opening-whitespace-legacy, special-render-opening-whitespace-runes
- html tag, runes (error) / legacy (allowed): special-html-opening-whitespace-runes, special-html-opening-whitespace-legacy
- const tag, runes / legacy: special-const-opening-whitespace-runes, special-const-opening-whitespace-legacy
- debug tag, runes / legacy: special-debug-opening-whitespace-runes, special-debug-opening-whitespace-legacy
- declaration tag not subject (must not trigger, runes): decl-syntax (`{ let g = 1 }`)

## The snippet block ([[sec-snippet-block]])

### snippet.syntax
- parameters with defaults, destructuring, trailing comma, white space around the list and the name: snippet-syntax-forms
- default value that is a parenthesized sequence: snippet-params-default-sequence
- legacy mode acceptance: snippet-syntax-forms, snippet-recursion (no runes)
- missing `}` after the parameter list: snippet-missing-close-brace
- missing `)`: snippet-missing-close-paren

### snippet.syntax.type-parameters
- [TS] true, type parameters and annotations: snippet-syntax-typescript
- [TS] true, optional parameters, annotated destructuring, annotations with defaults: snippet-syntax-typescript-optional
- [TS] false, type parameters alone (`expected_token`): snippet-type-parameters-without-ts
- [TS] false, annotation (`js_parse_error`): snippet-type-annotation-without-ts
- [TS] false, type parameters with an annotation (TS retry, `js_parse_error`): snippet-type-parameters-annotation-without-ts
- [TS] false, type parameters without annotations, TypeScript syntax elsewhere (TS retry, `js_parse_error`): snippet-type-parameters-ts-later-without-ts (later in the template), snippet-type-parameters-ts-body-without-ts (in the snippet body)

### snippet.syntax.whitespace
- `#snippet(`: snippet-missing-whitespace
- `#snippetfoo`: snippet-missing-whitespace-name

### snippet.syntax.name
- no identifier: snippet-name-missing
- reserved words `let`, `arguments`, `await`: snippet-name-reserved, snippet-name-reserved-arguments, snippet-name-reserved-await

### snippet.syntax.parameters-required
- `{#snippet foo}`: snippet-parameters-required

### snippet.syntax.parameters-invalid
- duplicate parameter: snippet-parameters-duplicate
- `await` as a parameter: snippet-parameters-await

### snippet.opening-whitespace
- runes, opening tag: snippet-opening-whitespace-runes
- legacy, opening tag allowed: snippet-opening-whitespace-legacy
- runes, closing tag allowed (must not trigger): snippet-closing-whitespace-runes

### snippet.rest-parameter
- only parameter / after others: snippet-rest-parameter, snippet-rest-parameter-after-others
- rest inside a pattern allowed: snippet-rest-in-pattern

### snippet.parameter-assignment
- assignment, update of a destructured name, `bind:`: snippet-parameter-assignment, snippet-parameter-update-destructured, snippet-parameter-bind
- destructuring assignment target (EF): snippet-parameter-assignment-destructuring
- `for`-`of` head (EF): snippet-parameter-assignment-for-of
- `for`-`in` head: n/a, same branch of the rule as `for`-`of` (one expected failure is enough to pin the defect)
- compound assignment (`value += 1`, compiler-errors/invalid-snippet-mutation): covered by snippet-parameter-assignment (same branch: an assignment expression)
- property assignment allowed (compile, runtime): snippet-parameter-member-assignment, snippet-parameter-member-mutation

### snippet.duplicate
- two snippet blocks in one fragment: snippet-duplicate-name
- parameter vs declaration tag / const tag / snippet block at the top level of the body: snippet-duplicate-parameter-body, snippet-duplicate-parameter-const-tag, snippet-duplicate-parameter-snippet
- top-level snippet vs instance binding: snippet-duplicate-instance
- near miss, redeclaration in a nested fragment: snippet-parameter-shadowed-nested

### snippet.scope.hoisting
- render tag before the block, also from a nested fragment: snippet-hoisting
- const tag initializer before the block: snippet-hoisting-const
- in the instance script: 03-scoping (scope.top-level-snippet)

### snippet.scope.recursion
- self and mutual recursion: snippet-recursion
- exported recursive snippet: snippet-export-recursive

### snippet.scope.closure
- instance state, each context, const tag, current values after updates: snippet-closure
- each context through a snippet prop of a component: 03-scoping/snippet-in-component-sees-each-item
- snippet in an element, state of a declaration tag around the element (EF): snippet-in-element-shares-state

### snippet.scope.not-outside
- element (client): snippet-scope-not-outside
- element (server, EF): snippet-scope-not-outside-server
- block branch and another snippet, all modes, after removal and re-creation of the branch: snippet-scope-not-outside-block
- sibling elements declaring the same name (client; the server is the defect of the NOTE): snippet-scope-sibling-elements

### snippet.export.valid
- export and alias, rendered by another component, reactive arguments: snippet-export
- module bindings, imports, globals, parameters, nested snippets: snippet-export-module-and-import
- through another top-level snippet and recursion (visited list), development mode: snippet-export-recursive

### snippet.export.invalid
- instance binding, indirect through another snippet, declaration tag, store subscription, nested snippet: snippet-export-instance-reference, snippet-export-indirect-reference, snippet-export-declaration-tag, snippet-export-store, snippet-export-nested

### snippet.export.module-visible
- exportable: snippet-export-module-visible
- not exportable (resolves to a global): snippet-export-module-not-visible

### snippet.export.instance
- exportable and non-exportable snippets, rendered by a parent: snippet-export-instance

### snippet.value.function
- `typeof`: snippet-value-typeof, snippet-value-pass-in-script-dev

### snippet.value.identity
- repeated evaluation, from the script and the template: snippet-value-typeof

### snippet.value.direct-call
- client dev, no arguments / wrong arguments: snippet-direct-call-dev, snippet-direct-call-args-dev
- server dev: snippet-direct-call-server-dev
- passing a snippet (not calling it) must not trigger: snippet-value-pass-in-script-dev
- production: n/a, implementation-defined (Annex E)

### snippet.value.stringify
- client dev, server dev: snippet-stringify-dev, snippet-stringify-server-dev
- children snippet, all modes: snippet-children-stringify-dev
- production: n/a, implementation-defined (Annex E)

### snippet.render.body
- body at the position of the render tag: snippet-render-instances, snippet-hoisting
- SVG body: snippet-namespace-svg

### snippet.render.instances
- separate DOM and declaration tag state: snippet-render-instances

### snippet.params.values
- missing / extra arguments: snippet-params-missing

### snippet.params.defaults
- used when undefined, not evaluated otherwise, reads earlier parameters: snippet-params-defaults
- defaults in all syntax forms and on the server: snippet-syntax-forms, snippet-server, snippet-params-default-sequence, snippet-syntax-typescript-optional
- closure reading a later parameter (EF client): snippet-params-default-closure

### snippet.params.defaults-reactive
- follows the signals of the default; argument defined again: snippet-params-defaults-dependencies, snippet-params-defaults-reactive

### snippet.params.defaults-tdz
- a name of the same pattern: snippet-params-default-tdz-same-parameter-server, snippet-params-default-tdz-same-parameter-dev
- client dev: snippet-params-default-tdz-dev
- server: snippet-params-default-tdz-server

### snippet.params.defaults-tdz.lazy
- its own parameter, a name of the same pattern: snippet-params-default-tdz-same-parameter
- client production: snippet-params-default-tdz

### snippet.params.destructuring
- nested patterns, defaults and rest in patterns: snippet-syntax-forms, snippet-rest-in-pattern, snippet-server

### snippet.params.destructuring-nullish
- client production and dev (missing argument, `null`): snippet-params-destructuring-nullish, snippet-params-destructuring-nullish-dev
- server: snippet-params-destructuring-nullish-server
- not read: n/a, implementation-defined (Annex E)

### snippet.params.reactive
- in place, plain and destructured parameter, all modes: snippet-params-reactive
- after hydration, node identity: snippet-hydrate-sibling

### snippet.destroy
- DOM removed, effect teardowns of a nested component run: snippet-destroy

### snippet.server
- arguments, defaults, destructuring: snippet-server
- TypeError of a nullish destructured argument: snippet-params-destructuring-nullish-server

### snippet.hydrate
- adoption and reactivity after hydration: snippet-params-reactive, snippet-hydrate-sibling

## Snippets passed to components ([[sec-snippets-children]])

### snippet.props.named
- snippet blocks as props: snippet-prop-named
- snippet as an attribute value: snippet-prop-explicit
- svelte:component: snippet-prop-svelte-component-override

### snippet.props.named-scope
- not visible outside the element: snippet-prop-named

### snippet.props.children
- implicit content: snippet-children-implicit
- U+00A0 / U+2003 content: snippet-children-nbsp-content
- element with a slot attribute excluded: snippet-children-slot-attribute
- only tags: snippet-children-tags-only
- svelte:fragment without slot attribute: snippet-children-svelte-fragment
- svelte:component content: snippet-children-svelte-component
- development-mode stringification of children: snippet-children-stringify-dev

### snippet.props.children-whitespace
- white space, comment, snippet blocks only: snippet-children-absent
- comment next to an explicit children snippet: snippet-children-explicit-comment

### snippet.props.children-explicit
- with parameters: snippet-children-explicit
- next to a comment, next to white-space character references: snippet-children-explicit-comment, snippet-children-no-conflict-char-ref

### snippet.props.children-override
- covered by 15-components/children-preserve-whitespace-override

### snippet.props.children-reactive
- parent state change: snippet-children-implicit, snippet-children-svelte-component

### snippet.props.children-attribute
- attribute wins over content: snippet-children-attribute

### snippet.props.shadowing
- expression attribute, shorthand, `bind:`, text attribute, dotted component name: snippet-prop-shadowing, snippet-prop-shadowing-shorthand, snippet-prop-shadowing-bind, snippet-prop-shadowing-string, snippet-prop-shadowing-dotted
- spread and `on:` not considered (must not trigger): snippet-prop-shadowing-spread, snippet-prop-shadowing-on-directive
- svelte:component / svelte:self not subject: snippet-prop-shadowing-svelte-component, snippet-prop-shadowing-svelte-self

### snippet.props.shadowing-dynamic
- svelte:component runtime: snippet-prop-svelte-component-override
- svelte:self compile: snippet-prop-shadowing-svelte-self

### snippet.props.let-conflict
- component, svelte:component, svelte:self: snippet-children-let-conflict, snippet-children-let-conflict-svelte-component, snippet-children-let-conflict-svelte-self
- `let:` with a value: snippet-children-let-conflict-expression
- other snippet name, slot attribute (must not trigger): snippet-children-let-other-snippet, snippet-children-let-slot-attribute

### snippet.props.conflict
- text, const tag, declaration tag, `&nbsp;` (EF): snippet-children-conflict, snippet-children-conflict-const, snippet-children-conflict-decl, snippet-children-conflict-nbsp
- svelte:component, svelte:self: snippet-children-conflict-dynamic, snippet-children-conflict-svelte-self
- element / svelte:fragment with a slot attribute: snippet-children-conflict-slot-element, snippet-children-conflict-slot-fragment
- white space, comments, other snippets, regular elements (must not trigger): snippet-children-no-conflict
- character references decoding to white space (must not trigger): snippet-children-no-conflict-char-ref

### snippet.props.const-reference-async
- snippet prop, failed snippet (declaration tag), pending snippet (const tag): snippet-prop-const-reference-async, snippet-boundary-const-reference-async, snippet-boundary-const-reference-async-pending
- nested component and own declarations (must not trigger): snippet-prop-const-reference-async-ok
- snippet nested in an element of the content (must not trigger, EF): snippet-prop-const-reference-async-nested

### snippet.props.const-reference
- ReferenceError (client): snippet-prop-const-reference
- ReferenceError (server): snippet-prop-const-reference-server
- hydrate: n/a, server rendering throws, so hydration cannot start
- nested component reads outer const tags: snippet-prop-const-nested-ok
- another binding of the same name in scope, or a value known at compile time: n/a, implementation-defined (Annex E)

### snippet.props.boundary-const-reference
- failed snippet, const tag and declaration tag, current values: snippet-boundary-const-reference
- pending snippet: n/a, a pending snippet is rendered only with `experimental.async`, where the reference is rejected
- server, const tag and declaration tag, `pending` and `failed` (EF server): snippet-boundary-const-reference-server-pending, snippet-boundary-const-reference-server-failed
- client, declaration tags whose values are not known at compile time (EF client, hydrate): snippet-boundary-declaration-reference

### snippet.props.invalid-default
- no content, only white space or comments, attribute `children`: snippet-children-let-no-content
- `let:` directive, all modes: snippet-children-invalid-default
- renamed children prop: snippet-children-invalid-default-renamed

## The render tag ([[sec-render-tag]])

### render.syntax
- forms of the clause: render-syntax-forms, render-bind-then-call
- redundant parentheses: render-parenthesized-call
- computed members and optional chains: render-callee-member-forms

### render.invalid-expression
- identifier, member, `new`, optional chain ending in a property, sequence, tagged template: render-invalid-identifier, render-invalid-member, render-invalid-new, render-invalid-optional-member, render-invalid-sequence, render-invalid-tagged-template
- near miss, parenthesized call: render-parenthesized-call

### render.spread-argument
- spread argument: render-spread-argument

### render.call-apply-bind
- `call`, `apply`, `?.apply`, `bind`, computed identifier `call`: render-call, render-invalid-apply, render-apply-optional, render-invalid-bind, render-invalid-call-computed-identifier
- computed string `'call'`, call of the result of `bind` (must not trigger): render-call-computed-string, render-bind-then-call

### render.renders
- all syntax forms: render-syntax-forms
- store subscription callee: render-store-callee

### render.args-reactive
- arguments change in place: snippet-params-reactive

### render.callee-change
- conditional callee, same snippet kept: render-callee-change
- snippet prop replaced: render-prop-change
- store callee, member callees: render-store-callee, render-callee-member-forms

### render.optional
- nullish, then set, then nullish (parent and child): render-optional
- optional chains with computed members: render-callee-member-forms
- const tag value switching: const-snippet-value
- server (outputs nothing): render-optional

### render.nullish
- prop, member of a const object: render-nullish-dev, render-nullish-member-dev
- state variable, snippet parameter: render-nullish-state-dev, render-nullish-param-dev
- after an update: render-nullish-after-update-dev
- non-reactive binding (some exception): render-nullish-nonreactive-dev
- class declaration (some exception): render-nullish-class-declaration-dev
- server and production: n/a, implementation-defined (Annex E)

### render.server
- arguments, defaults: snippet-server
- optional nullish: render-optional

## createRawSnippet ([[sec-create-raw-snippet]])

### snippet.raw.render
- trimmed element: raw-snippet-client, raw-snippet-trim
- setup nullish: raw-snippet-setup-nullish

### snippet.raw.getters
- one getter per argument, none for a missing one: raw-snippet-trim
- tracked by a setup effect: raw-snippet-client, raw-snippet-setup-inserted (client, hydrate)

### snippet.raw.setup
- called with the inserted element: raw-snippet-client
- inserted between its siblings before setup is called: raw-snippet-setup-inserted (whether the branch is already connected is not specified, so it is not asserted)
- inserted in an item that an update adds to an each block, without other content (EF client, hydrate): raw-snippet-setup-each-item-added
- effect created by setup after mount destroyed with the snippet: raw-snippet-setup-inserted (client, hydrate: the snippet is first rendered after hydration)
- effect created by setup during the first render destroyed with the snippet: raw-snippet-setup-effect-destroyed (client and hydrate: expected failure, sec-annex-f-raw-snippet-effect, sveltejs/svelte#16331; server checks only the HTML)
- `null` / `undefined`: raw-snippet-setup-nullish (all modes; setup is not called on the server)
- server: n/a for setup itself, setup is not called on the server (snippet.raw.server)

### snippet.raw.teardown
- teardown on destroy: raw-snippet-client

### snippet.raw.not-reactive
- render called once: raw-snippet-client

### snippet.raw.single-element
- two elements: raw-snippet-single-element-dev
- leading comment: raw-snippet-comment-first-dev
- one element, no warning: raw-snippet-trim

### snippet.raw.server
- trimmed render output, setup not called: raw-snippet-server

### snippet.raw.hydrate
- adoption, setup with the adopted element: raw-snippet-hydrate

## The HTML tag ([[sec-html-tag]])

### html-tag.syntax
- arbitrary expressions: html-tag-syntax

### html-tag.custom-renderer
- compile option module: html-tag-custom-renderer
- svelte:options module: html-tag-custom-renderer-options
- DOM component (must not trigger): html-tag-custom-renderer-dom, html-tag-custom-renderer-options-null

### html-tag.insert
- markup without escaping, runes and legacy: html-tag-insert, html-tag-legacy-update
- inside svelte:head, block, child component: html-tag-in-head
- text values: html-tag-text-siblings

### html-tag.nullish
- undefined, null: html-tag-nullish-and-tostring
- update to null and back: html-tag-update, html-tag-only-child-update

### html-tag.tostring
- number, object, boolean: html-tag-nullish-and-tostring
- Symbol: n/a, implementation-defined (Annex E)

### html-tag.siblings
- between text: html-tag-insert, html-tag-text-siblings
- first/last child next to a block, between elements: html-tag-anchor-positions
- root of a child component: html-tag-component-root
- next to a table row: html-tag-table-rows

### html-tag.update
- replaced, equal value unchanged: html-tag-update
- sole, equal value keeps the nodes: html-tag-only-child-same-value
- legacy mode, empty string: html-tag-legacy-update
- in head, foreign object, component root, table rows: html-tag-in-head, html-tag-foreign-object, html-tag-component-root, html-tag-table-rows
- after hydration from empty values: html-tag-hydrate-empty

### html-tag.namespace
- SVG only child / siblings / component namespace option: html-tag-svg-namespace, html-tag-svg-namespace-siblings, html-tag-svg-namespace-option
- MathML only child / siblings: html-tag-mathml-namespace-only-child, html-tag-mathml-namespace-siblings
- svg created by an update: html-tag-svg-in-if
- foreignObject (HTML namespace): html-tag-foreign-object

### html-tag.only-child
- parsing context (table, sibling, svelte:element): html-tag-only-child-context
- asynchronous expression: html-tag-only-child-async
- update replaces all children (nodes added outside Svelte): html-tag-only-child-replaces-children (all modes; this is observable without node identity, so the former Annex E bullet on wholesale replacement was removed)
- update cycle with null: html-tag-only-child-update
- non-sole inside tbody: html-tag-table-rows

### html-tag.scripts
- script not executed: html-tag-script-not-executed

### html-tag.server
- verbatim output, nullish: html-tag-insert, html-tag-nullish-and-tostring
- misnested markup verbatim: html-tag-legacy-update (testServer checks the raw server string; `ssrHtml` cannot, because the HTML comparison repairs it)
- head: html-tag-in-head

### html-tag.hydrate.adopt
- same value: html-tag-hydrate-same
- empty value on both sides: html-tag-hydrate-empty
- mismatch keeps server nodes: html-tag-hydrate-mismatch
- empty comment in the value (EF): html-tag-hydrate-empty-comment, html-tag-hydrate-empty-comment-sole

### html-tag.hydrate.mismatch
- different non-empty values: html-tag-hydrate-mismatch
- empty server value (EF): html-tag-hydrate-client-only
- empty client value: n/a, implementation-defined (Annex E)

### html-tag.hydrate.warning
- warning: html-tag-hydrate-mismatch, html-tag-hydrate-client-only (EF)
- no warning for equal values, for empty values: html-tag-hydrate-same, html-tag-hydrate-empty
- svelte-ignore: html-tag-hydrate-warning-ignored

## The const tag ([[sec-const-tag]])

### const.syntax
- identifier, destructuring, parenthesized sequence: const-syntax
- type annotation with / without [TS]: const-type-annotation-ts, const-type-annotation-without-ts
- missing `=`, `;`: const-missing-initializer, const-semicolon

### const.sequence
- two declarators, comment before the sequence (EF): const-sequence, const-sequence-comment
- parenthesized sequence (must not trigger): const-syntax

### const.placement
- every allowed parent: const-placement-allowed
- slot elements (legacy): const-placement-slot-element, const-placement-slot-special, const-legacy-slot
- rejected: top level, element, svelte:element, svelte:head, svelte:self: const-placement-top-level, const-placement-element, const-placement-svelte-element, const-placement-svelte-head, const-placement-svelte-self
- runtime in svelte:boundary, branches of if and each: const-boundary-reactive, const-legacy-branches

### const.runes-in-initializer
- `$state` / `$state.raw`: 04-state/placement-const-tag, 04-state/placement-const-tag-raw
- `$derived`, `$derived.by`: const-derived-initializer, const-rune-derived-by
- `$props`, `$props.id`, `$bindable`: const-props-initializer, const-rune-props-id, const-rune-bindable
- `$effect`, `$effect.pre`: const-rune-effect, const-rune-effect-pre
- other runes allowed: const-rune-other

### const.assignment
- assignment / `bind:`: const-assignment, const-bind

### const.cycle
- two, three tags, svelte:boundary (EF): const-cycle-legacy, const-cycle-legacy-three, const-cycle-legacy-boundary
- runes mode (must not trigger): const-cycle-runes-no-error

### const.value
- identifier and destructuring: const-value-and-reactivity
- computed keys, literal keys, nested rest, defaults, each and await branches (legacy): const-legacy-destructuring
- if/else-if/else, each else (legacy): const-legacy-branches
- shadowing in nested each and inside functions (legacy): const-legacy-shadowing
- let: values in slots (legacy): const-legacy-slot
- snippet value: const-snippet-value, snippet-hoisting-const
- closure reading a later const tag (EF client), recursive function (EF client): const-forward-reference-closure, const-forward-reference-closure-dev, const-recursive-function

### const.reactive
- runes: const-value-and-reactivity, const-boundary-reactive, const-snippet-value
- legacy: const-legacy-order, const-legacy-destructuring, const-legacy-branches, const-legacy-closure-invalidate, const-legacy-shadowing, const-legacy-iife-dependency, const-legacy-each-item-mutation, const-legacy-slot

### const.lazy
- evaluated once per change (client): const-lazy; an element with a snippet block in the fragment (EF): snippet-in-element-const-once
- server: n/a, the server evaluates eagerly (const.server)

### const.before-use
- read before the tag: const-value-and-reactivity

### const.legacy-order
- forward reference: const-legacy-order
- order of first reference: const-legacy-order-reference-order
- svelte:boundary (EF client): const-legacy-order-boundary
- referenced across a declaration tag (server): decl-const-order-legacy-moved
- default values and computed keys of the pattern: n/a, implementation-defined (Annex E)

### const.forward-reference-runes
- client dev: const-forward-reference-runes-dev (runes via `<svelte:options runes />`; server and hydrate: n/a, server rendering throws, checked by const-forward-reference-server)
- the later tag has a pattern and an outer binding has the same name, client dev (EF): const-forward-reference-pattern-dev
- server: const-forward-reference-server
- closure is not a read: const-forward-reference-closure, const-forward-reference-closure-dev (EF client)

### const.forward-reference-runes.lazy
- client production: const-forward-reference-runes

### const.server
- once each, source order (runes): const-server
- dependency order (legacy): const-server-legacy-order, const-legacy-order-reference-order
- ReferenceError for a forward read (runes): const-forward-reference-server

## The declaration tag ([[sec-declaration-tag]])

### decl.syntax
- forms (declarators, patterns, no initializer, `;`, white space): decl-syntax
- `{const x}`, `{let}`, two declarations, end of input: decl-const-without-initializer, decl-let-alone, decl-two-declarations, decl-eof
- type annotations with / without [TS]: decl-type-annotation-ts, decl-type-annotation-without-ts
- duplicates: decl-duplicate, decl-duplicate-instance

### decl.syntax.not-declaration
- `{letter}`, `{type = 1}`: decl-syntax
- expressions starting with `type`: decl-type-expressions-ts, decl-type-expressions-ts-more
- `var` followed by a non-ASCII identifier part (EF): decl-var-non-ascii-identifier
- `{function foo() {}}`: decl-function-expression-tag

### decl.invalid-type
- `var` (with initializer, alone), `interface`, `enum`: decl-var, decl-var-alone, decl-interface, decl-enum
- labeled statement, type alias, const enum: decl-invalid-type-labeled, decl-type-alias-ts, decl-invalid-type-const-enum-ts
- `var$` (must not trigger, EF): decl-var-dollar-identifier
- expressions starting with `type` (must not trigger): decl-type-expressions-ts, decl-type-expressions-ts-more

### decl.legacy
- `export let`, `export { a }`, label, compile option, svelte:options, `$$props`, `$$restProps`: decl-legacy-mode, decl-legacy-export-specifier, decl-legacy-label, decl-legacy-option, decl-legacy-svelte-options, decl-legacy-props-reference, decl-legacy-rest-props
- unmarked legacy component, export of a const (must not trigger): decl-unmarked-legacy, decl-legacy-export-const

### decl.runes
- `$props`, `$props.id`, `$bindable`, `$effect`, `$effect.pre`: decl-props, decl-props-id, decl-bindable, decl-effect, decl-rune-effect-pre
- nested `$state`: decl-rune-nested
- allowed runes: decl-rune-other, decl-state, decl-derived-by

### decl.const-assignment
- assignment: decl-const-assignment

### decl.const-binding
- `$state`, `$derived`: decl-const-bind-state, decl-const-bind-derived
- `let` state bound (must not trigger): decl-state-bind

### decl.await.option
- plain declarator, `$derived` argument: decl-await-option, decl-await-option-derived
- inside a function (must not trigger): decl-await-option-function

### decl.warn.referenced-locally
- same fragment, primitive state / derived / raw: decl-warn-referenced-locally-state, decl-warn-referenced-locally-derived, decl-warn-referenced-locally-raw
- later declarator of the same tag: decl-warn-referenced-locally-same-tag
- block branch: decl-warn-referenced-locally-branch
- const tag reading a root-fragment declaration: decl-warn-referenced-locally-const-tag
- must not trigger: `$derived` argument, nested element, instance state, const tag in the same branch, object state: decl-warn-referenced-locally-derived-arg, decl-warn-referenced-locally-element, decl-warn-referenced-locally-instance, decl-warn-referenced-locally-nested-const, decl-warn-referenced-locally-object
- arguments of `$inspect`: `decl-warn-referenced-locally-inspect`, `decl-warn-referenced-locally-inspect-expression`, `decl-warn-referenced-locally-inspect-const-tag` (the last two are expected failures, Annex F); patterns: `decl-warn-referenced-locally-pattern`, `decl-warn-referenced-locally-const-tag-pattern`; read before the declaration tag: implementation-defined

### decl.placement
- root, element, if, each, key, snippet, component: decl-placement
- else branches, await branches, boundary, svelte:element, svelte:head: decl-placement-more
- title, textarea (rejected): decl-placement-title, decl-placement-textarea
- keyed each with animate: decl-animate-each
- element on the server: decl-server-derived-in-element

### decl.scope
- local to the element: decl-placement
- shadows instance state: decl-shadows-outer-state

### decl.const-order
- runes (both directions): decl-const-order-runes
- unmarked legacy (EF server, hydrate): decl-const-order-unmarked
- legacy, a const tag moved before the declaration tag (server): decl-const-order-legacy-moved
- content of svelte:boundary (EF client, hydrate): const-boundary-reads-declaration, const-boundary-reads-declaration-dev

### decl.evaluate-once
- once, not reactive: decl-evaluate-once; an element with a snippet block in the fragment (EF): snippet-in-element-declarations-once
- per instance (key block): decl-reevaluated-per-instance
- branch re-creation reads the current value: decl-state-if-recreated
- server: decl-server

### decl.before-use
- read before the tag: decl-evaluate-once

### decl.let-plain
- runes, legacy: decl-let-plain, decl-let-unmarked-not-reactive
- another expression of the fragment is updated: n/a, implementation-defined (Annex E)

### decl.state
- each item, `$state.raw`: decl-state
- per instance, key block: decl-reevaluated-per-instance
- if branch re-created: decl-state-if-recreated
- bind:value, bind:this: decl-state-bind, decl-state-bind-this
- shadowing: decl-shadows-outer-state
- server: decl-server

### decl.derived
- `$derived`: decl-state, decl-state-if-recreated
- `$derived.by`: decl-derived-by
- server: decl-server, decl-server-derived-in-element

### decl.destructuring
- patterns and declarators, runes: decl-destructuring
- several declarators with `await`: decl-await-multiple-declarators

### decl.await.once
- one declarator: decl-await
- several declarators, client and server (mutation `DeclarationTag.js:83:14`, killed in a manual run, see below): decl-await-multiple-declarators

### decl.await.derived
- re-evaluated: decl-await

### decl.await.context
- after an awaited `$derived` (EF client, hydrate): 08-async/declaration-tag-context-after-awaited-derived
- after a declarator without a rune whose initializer ends with an await (EF client, hydrate): decl-await-context-plain-declarator

### decl.await.destroyed
- branch destroyed while a declaration tag is suspended: decl-await-destroyed (client only: the server renders the pending snippet)
- remaining declarators of the suspended tag: n/a, implementation-defined (Annex E)

### decl.tdz
- unmarked legacy, client production / dev: decl-tdz, decl-tdz-dev
- unmarked legacy, server: decl-tdz-server
- runes, client production / dev: decl-tdz-runes, decl-tdz-runes-dev
- runes, server: decl-tdz-runes-server
- hydrate: n/a, server rendering throws, so hydration cannot start

## The debug tag ([[sec-debug-tag]])

### debug.syntax
- no, one, several, parenthesized arguments: debug-syntax
- `{@debugx}`: debug-no-arguments
- trailing comma: debug-trailing-comma

### debug.invalid-arguments
- literal, member, second argument: debug-literal, debug-member, debug-second-argument

### debug.log
- arguments, snapshot: debug-log, debug-snapshot
- no arguments: debug-no-arguments
- development mode: debug-log-dev
- argument from an awaited const tag (async): debug-await-const
- hydration: debug-hydrate-sibling

### debug.log.uncloneable
- function argument (dev): debug-snapshot-uncloneable

### debug.rerun
- argument and deep change, unrelated state (no log): debug-log
- development mode: debug-log-dev
- one log per flush: debug-rerun-batched
- after hydration: debug-hydrate-sibling

### debug.legacy-rerun
- reassignment (EF): debug-legacy-rerun

### debug.server
- once: debug-server, debug-hydrate-sibling
- async rendering: debug-await-const

## Mutation testing gaps (Annex G, `tools/mutation/triage.json`)

- `src/compiler/phases/3-transform/server/visitors/DeclarationTag.js:83:14` EqualityOperator (several assignments in async server rendering; Annex G lists it as 83:15): decl-await-multiple-declarators. Verified by hand in a tools/mutation slot (`assignments.length === 1` changed to `!== 1`): the test fails in server mode (`<p>1 a 1</p>` instead of `<p>1 11 ab 1</p>`) and hydrate mode; decl-await still passes. tools/mutation/run.js has not been run again, so triage.json and Annex G still list the mutant as a gap until the next run.

## Svelte test samples in scope

Samples of `packages/svelte/tests` (sveltejs/svelte at the reference version) whose subject is a construct of this chapter, with the test that ports or covers them. "covered" means an existing test asserts the same observable behavior; "n/a" gives the reason it is not ported here.

### runtime-runes
- async-debug-awaited-expression: debug-await-const
- async-declaration-closure-read, async-declaration-tag, async-declaration-tag-2, async-reference-in-snippet, async-snippet-coordinated-mount, async-fork-snippet-dev, async-fork-uninitialized-debug: n/a, asynchronous rendering and forks (08-async); the declaration tag behavior with `await` is covered by decl-await, decl-await-multiple-declarators
- async-render-tag, async-hydrate-html-tag: ported by 08-async
- async-html-tag, await-html-hydration: covered by the 08-async ports of async-hydrate-html-tag and server-side-rendering/async-html-tag (an HTML tag with an awaited value, hydrated without warnings); the parsing context of an asynchronous HTML tag is html-tag-only-child-async
- const-snippet-reactive: const-snippet-value
- const-tag-boundary: const-boundary-reactive
- const-tag-boundary-deprecated-usage: covered by snippet-boundary-const-reference
- create-raw-snippet-invalid-render: raw-snippet-comment-first-dev
- debug-tag-object: debug-log-dev
- declaration-tag-multiple-declarators: covered by decl-destructuring and decl-syntax (leading white space)
- declaration-tag-shadows-reassigned-state: decl-shadows-outer-state
- declaration-tags: decl-state-if-recreated
- declaration-tags-each: decl-state-bind-this
- declaration-tags-no-script: covered by decl-destructuring
- html-tag-contenteditable: html-tag-only-child-replaces-children
- html-tag-empty: covered by html-tag-nullish-and-tostring
- html-tag-escaping: covered by html-tag-insert (JavaScript escapes in string literals are ECMAScript)
- html-namespace-infer-a-tag: n/a, namespace inference of elements (02-markup)
- html-entity-line-feed: n/a, character references in attributes (02-markup)
- hydration-html-changed-ignored: covered by html-tag-hydrate-warning-ignored
- invalid-html-ssr, invalid-html-ssr-ancestor: n/a, hydration repairs (18-ssr-hydration)
- lifecycle-render-order-for-children*: n/a, component lifecycle (15-components)
- slot-svelte-fragment-render-tag: snippet-children-svelte-fragment
- snippet: covered by snippet-render-instances, snippet-export-recursive (development mode)
- snippet-access-in-script: snippet-value-pass-in-script-dev
- snippet-after-text: covered by snippet-children-implicit
- snippet-argument, snippet-argument-destructured, snippet-argument-destructured-multiple, snippet-argument-multiple: covered by snippet-params-reactive
- snippet-argument-call-expression: n/a, how often an argument expression is evaluated is implementation-defined (Annex E)
- snippet-block-without-render-tag-dev, snippet-children-without-render-tag-dev: covered by snippet-stringify-dev, snippet-children-stringify-dev
- snippet-block-without-render-tag-prod, snippet-children-without-render-tag-dev-prod: n/a, stringification outside development mode is implementation-defined (Annex E)
- snippet-comment-sibling: snippet-children-explicit-comment
- snippet-complicated-defaults: covered by snippet-params-defaults-reactive and snippet-params-defaults-dependencies
- snippet-const: covered by snippet-closure
- snippet-const-same-block: snippet-hoisting-const
- snippet-deconflict: snippet-scope-sibling-elements
- snippet-default-arg: covered by snippet-params-defaults (the number of evaluations of a default beyond the minimum is implementation-defined, Annex E)
- snippet-destructure-array: covered by snippet-syntax-forms
- snippet-duplicate-children: covered by snippet-children-explicit
- snippet-dynamic-children: covered by snippet-children-implicit
- snippet-expressions: render-callee-member-forms
- snippet-hoisted-module, snippet-hoisted-module-2: snippet-export-recursive
- snippet-hoisting: n/a, a reference to a snippet inside a function of the instance script (03-scoping, scope.top-level-snippet)
- snippet-hoisting-2: covered by snippet-hoisting and snippet-recursion
- snippet-hoisting-3: covered by snippet-export
- snippet-hoisting-4: covered by snippet-closure (a snippet that reads an instance binding)
- snippet-invalid-call: covered by snippet-direct-call-dev, snippet-direct-call-server-dev
- snippet-namespace-1: covered by snippet-namespace-svg
- snippet-namespace-2: n/a, namespace of elements in foreignObject (02-markup)
- snippet-optional-arguments: covered by snippet-params-missing
- snippet-optional-arguments-defaults: snippet-params-default-sequence
- snippet-prop-explicit, snippet-prop-explicit-no-args: covered by snippet-prop-explicit
- snippet-prop-implicit: covered by snippet-prop-named
- snippet-prop-reactive, snippet-reactive, snippet-reactive-args: covered by render-prop-change and render-callee-change
- snippet-raw: covered by raw-snippet-client
- snippet-raw-component, snippet-raw-component-ssr-dev: n/a, server rendering and hydration of another application inside a raw snippet (18-ssr-hydration)
- snippet-raw-teardown: covered by raw-snippet-client
- snippet-ref: n/a, bind:this (11-bindings)
- snippet-scope: covered by 03-scoping/snippet-in-component-sees-each-item
- snippet-select: n/a, select and option elements (02-markup, 11-bindings)
- snippet-slot-let-error: covered by snippet-children-invalid-default
- snippet-slot-let-renamed-children-error: snippet-children-invalid-default-renamed
- snippet-slot-no-error: covered by snippet-children-nbsp-content (children rendered with an argument it ignores)
- snippet-spread, snippets-as-slots: n/a, legacy slots (Annex B, 91-legacy)
- snippet-store: render-store-callee
- snippet-top-level: n/a, a snippet as the default value of a prop (03-scoping, 06-props)
- snippet-typescript: snippet-syntax-typescript-optional
- snippet-undefined: render-nullish-after-update-dev
- snippet-whitespace: n/a, white space around snippet blocks (02-markup)
- svelte-meta-html-snippet, svelte-meta-html-update, svelte-meta-raw-snippet, svelte-meta-raw-snippet-boundary: n/a, development metadata of the runtime (implementation-defined)
- transition-snippet: ported by 13-transitions
- unhoist-function-accessing-snippet: n/a, a reference to a snippet inside a function of the instance script (03-scoping)
- validate-undefined-snippet-default-arg: covered by snippet-params-defaults
- each-dynamic-html: ported by 09-control-flow (each-keyed-html-and-render-move)
- custom-element-slot-in-snippet: n/a, custom elements (19-custom-elements)

### runtime-legacy
- slot-children-prop: n/a, a `children` prop of a legacy component that also has a default `<slot />`; the content is passed as the legacy default slot, not as the children snippet (Annex B; see the NOTE after snippet.props.children-attribute)
- const-tag: covered by const-legacy-order, const-legacy-order-reference-order
- const-tag-await-then, const-tag-await-then-destructuring, -computed-in-computed, -computed-props, -literals, -nested-rest: const-legacy-destructuring
- const-tag-component, const-tag-component-without-let, let-directive-and-const-tag, let-directive-and-const-tag-slotted: const-legacy-slot
- const-tag-dependencies, const-tag-each, const-tag-each-else, const-tag-if, const-tag-if-else, const-tag-if-else-if: const-legacy-branches
- const-tag-depends-on-const-tag: const-legacy-iife-dependency
- const-tag-each-arrow, const-tag-each-const, const-tag-each-function, const-tag-each-duplicated-variable1/2/3, const-tag-func-function, const-tag-shadow, const-tag-shadow-2: const-legacy-shadowing
- const-tag-each-destructure, -computed-in-computed, -computed-props, -literals, -nested-rest: const-legacy-destructuring
- const-tag-each-update: const-legacy-each-item-mutation
- const-tag-hoisting, const-tag-ordering: covered by const-legacy-order, const-value-and-reactivity
- const-tag-if-else-outro: ported by 13-transitions
- const-tag-invalidate: const-legacy-closure-invalidate
- raw-anchor-first-child, raw-anchor-first-last-child, raw-anchor-last-child, raw-anchor-next-sibling, raw-anchor-previous-sibling, raw-anchor-next-previous-sibling: html-tag-anchor-positions (the anchor nodes themselves are implementation-defined)
- raw-mustache-as-root, raw-mustache-inside-slot: html-tag-component-root
- raw-mustache-before-element: covered by html-tag-insert
- raw-mustache-inside-head, head-if-else-raw-dynamic: html-tag-in-head
- head-raw-dynamic: n/a, svelte:head of child components (16-special-elements); the HTML tag in the head is html-tag-in-head
- raw-mustaches: html-tag-legacy-update
- raw-mustaches-preserved: html-tag-only-child-same-value
- raw-mustaches-td-tr: html-tag-table-rows
- raw-svg: html-tag-svg-in-if
- svg-html-tag, svg-html-tag2, svg-html-tag4: covered by html-tag-svg-namespace, html-tag-svg-namespace-siblings
- svg-html-tag3: html-tag-foreign-object
- ignore-unchanged-raw: n/a, whether a template expression is evaluated again when unrelated state changes is a property of the reactivity model (07-reactivity), not of the HTML tag
- each-block-keyed-html, each-block-keyed-html-b: ported by 09-control-flow (each-keyed-html-and-render-move)
- html-entities*, html-non-entities-inside-elements, innerhtml-*, namespace-html, textarea-children, binding-contenteditable-html*: n/a, markup (02-markup) and bindings (11-bindings)

### server-side-rendering
- declaration-tags-transform: decl-server-derived-in-element
- raw-mustaches: html-tag-legacy-update
- head-html-and-component: html-tag-in-head
- head-raw-elements-content, head-svelte-components-raw-content, textarea-children: n/a, raw text elements and attributes (02-markup, 16-special-elements)
- async-html-tag, async-snippet, async-children, async-nullish-pending-snippet: ported by 08-async
- boundary-*: n/a, svelte:boundary (16-special-elements)

### hydration
- html-tag-hydration, raw-with-empty-line-at-top: html-tag-text-siblings
- head-html-and-component: html-tag-in-head
- no-reset-debug: debug-hydrate-sibling
- no-reset-snippet: snippet-hydrate-sibling
- raw: covered by html-tag-hydrate-same (node identity before and after hydration is not observable through the harness)
- raw-empty: html-tag-hydrate-empty
- raw-mismatch: covered by html-tag-hydrate-mismatch
- raw-mismatch-static: n/a, needs different client and server sources
- raw-repair: n/a, hydration repairs of invalid nesting (18-ssr-hydration)
- raw-svg: html-tag-svg-in-if, html-tag-svg-namespace (hydrate mode)
- snippet-raw-hydrate: covered by raw-snippet-hydrate
- standalone-snippet: covered by snippet-render-instances, snippet-recursion

### compiler-errors
- const-tag-cyclical: covered by const-cycle-legacy
- const-tag-sequence: covered by const-sequence, const-syntax
- const-tag-snippet-invalid-reference-1, -2: covered by snippet-boundary-const-reference-async, snippet-prop-const-reference-async, snippet-prop-const-reference-async-ok
- const-tag-whitespace: covered by special-const-no-whitespace
- declaration-tag-trailing-slash: decl-eof
- invalid-snippet-binding: covered by snippet-parameter-bind
- invalid-snippet-mutation: covered by snippet-parameter-assignment
- let-directive-children-snippet: covered by snippet-children-let-conflict, snippet-children-let-other-snippet
- let-directive-children-snippet-expression: snippet-children-let-conflict-expression
- malformed-snippet: snippet-missing-close-brace
- malformed-snippet-2: snippet-missing-close-paren
- raw-mustaches-whitespace: special-html-glued-name
- render-tag-invalid-call: render-invalid-apply
- slot-conflicting-with-render-tag: n/a, legacy slots (91-legacy/slot-snippet-conflict-slots-object)
- snippet-children-conflict: covered by snippet-children-conflict, snippet-children-no-conflict
- snippet-invalid-export: covered by snippet-export-instance-reference
- snippet-rest-args: covered by snippet-rest-parameter
- snippet-ts-annotation-no-lang: covered by snippet-type-annotation-without-ts
- ts-annotation-no-lang-const-tag: covered by const-type-annotation-without-ts
- ts-annotation-no-lang-declaration: decl-type-annotation-without-ts
- ts-annotation-no-lang-generic-snippet: snippet-type-parameters-annotation-without-ts

### validator
- animation-each-with-declaration-tag: decl-animate-each
- const-tag-conflict-1, const-tag-conflict-2: n/a, declaration_duplicate (03-scoping, scope.duplicate)
- const-tag-inside-key-block: covered by const-placement-allowed
- const-tag-invalid-rune-usage: covered by const-derived-initializer
- const-tag-placement-1, const-tag-placement-2: covered by const-placement-top-level, const-placement-element
- const-tag-placement-svelte-boundary: covered by const-placement-allowed
- const-tag-readonly-1, const-tag-readonly-2: covered by const-assignment, const-bind
- debug-invalid-args: covered by debug-member, debug-literal (a binary expression is another non-identifier)
- declaration-tag-already-declared: covered by decl-duplicate-instance
- declaration-tag-invalid-function: decl-function-expression-tag
- declaration-tag-invalid-type: covered by decl-var
- declaration-tag-invalid-type-2: decl-type-expressions-ts-more, decl-type-alias-ts
- declaration-tag-legacy-mode: covered by decl-legacy-mode
- declaration-tag-maybe-runes: covered by decl-unmarked-legacy
- declaration-tag-snippet-parameter: covered by snippet-duplicate-parameter-body, snippet-parameter-shadowed-nested
- declaration-tag-state-referenced-locally: decl-warn-referenced-locally-same-tag
- html-block-in-attribute, html-block-in-textarea: n/a, 02-markup (attr-value-special-tag, textarea-special-tag)
- non-invalid-node-placement-if-snippet: n/a, node placement rules (02-markup)
- snippet-already-declared: snippet-duplicate-instance
- snippet-shadowing-prop: snippet-prop-shadowing-string
- snippet-whitespace-ok: covered by snippet-syntax-forms
- bind-group-snippet-parameter: n/a, bind:group (11-bindings)

### runtime-browser
- html-tag-script, html-tag-script-2: covered by html-tag-script-not-executed

### custom-renderers (tested in 22-custom-renderers)
- html-tag: error-html-tag (the HTML tag is a compile error with a custom renderer); dom-component-allows-html-tag
- raw-snippet: raw-snippet-in-custom-renderer; raw-snippet-rendered-by-dom
- snippet, validate-snippet-args: covered by dev-snippets-and-boundary and snippets-cross-renderers (snippets with arguments render through the renderer, in development mode without errors); the snippet behavior itself is covered by snippet-server, snippet-params-* of this chapter
- boundary-failed-snippet-dev: boundary-failed-snippet, dev-snippets-and-boundary
- samples-dom dom-snippet-delegated-events, module-snippet-passthrough, snippet-from-custom-to-dom, snippet-from-dom-to-custom: dom-snippet-events-through-custom, module-snippet-passthrough, snippets-cross-renderers, raw-snippet-rendered-by-dom
