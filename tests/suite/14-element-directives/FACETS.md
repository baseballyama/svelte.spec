# Facets: 14-element-directives

For each requirement of `spec/14-element-directives`, the facets of CONTRIBUTING-style completeness and the tests that cover them (directory names under this folder), or `n/a` with a reason.

Facets: **basic** (positive case), **edge** (boundary values and edge inputs), **negative** (error or must-not paths), **modes** (client, server, hydrate; dev; runes and legacy; experimental.async), **interactions** (with other constructs), **dynamic** (updates, removal, re-insertion), **branches** (one test per observable algorithm branch).

Unless restricted by `modes`, every `runtime` test runs in client, server and hydrate mode, so "client/server/hydrate" names one test that runs in all three.

## use.syntax

- basic: use-syntax-forms
- edge: use-quoted-value (quotes, white space around =), use-syntax-forms (?. name, svelte:element, special elements)
- negative: see use.name.missing, use.value.invalid
- modes: compile: use-syntax-forms; runtime in legacy: use-legacy, use-name-member-legacy
- interactions: svelte:element / window / document / body: use-syntax-forms
- dynamic: n/a: syntax
- branches: quoted, unquoted, `=` with white space: use-quoted-value
- cited by: use-quoted-value, use-syntax-forms

## use.modifiers

- basic: use-modifiers-ignored
- edge: empty modifier `use:a|`: use-modifiers-ignored
- negative: empty name before `|`: use-missing-name-with-modifier
- modes: client/server/hydrate: use-modifiers-ignored; compile: use-syntax-forms
- interactions: n/a: modifiers are discarded
- dynamic: n/a
- branches: one, several, empty: use-modifiers-ignored
- cited by: use-modifiers-ignored, use-syntax-forms

## use.sequence

- basic: use-sequence
- edge: side effects of earlier operands run: use-sequence
- negative: n/a: no error applies on elements (contrast attach.component.sequence)
- modes: client/server/hydrate: use-sequence
- interactions: n/a
- dynamic: n/a: covered by use.update
- branches: single branch
- cited by: use-sequence

## use.name.missing

- basic: use-missing-name
- edge: name empty before modifiers: use-missing-name-with-modifier
- negative: (this is the negative path)
- modes: n/a: compile-time rule; the parser and analysis do not depend on the generate target, dev or the runes mode beyond what is listed
- interactions: n/a
- dynamic: n/a
- branches: `use:`, `use:|x`
- cited by: use-missing-name, use-missing-name-with-modifier

## use.value.invalid

- basic: use-value-text
- edge: empty quotes: use-value-empty-quotes; `/`: use-value-slash
- negative: two chunks, quoted: use-value-two-chunks; two chunks, unquoted `{x}{y}`: use-value-unquoted-two-chunks; unquoted text `use:a=x`: use-value-unquoted-text; expression followed by text: use-value-unquoted-chunks
- modes: n/a: compile-time rule; the parser and analysis do not depend on the generate target, dev or the runes mode beyond what is listed
- interactions: n/a
- dynamic: n/a
- branches: near-miss positive (one quoted expression chunk): use-value-quoted-expression
- cited by: use-value-empty-quotes, use-value-quoted-expression, use-value-slash, use-value-text, use-value-two-chunks, use-value-unquoted-chunks, use-value-unquoted-text, use-value-unquoted-two-chunks

## use.component

- basic: use-on-component
- edge: svelte:component: use-on-svelte-component; svelte:self (legacy): use-on-svelte-self
- negative: (negative path)
- modes: n/a: compile-time rule; the parser and analysis do not depend on the generate target, dev or the runes mode beyond what is listed
- interactions: n/a
- dynamic: n/a
- branches: component tag, svelte:component, svelte:self
- cited by: use-on-component, use-on-svelte-component, use-on-svelte-self

## use.await

- basic: use-await
- edge: on svelte:window: use-await-special-element
- negative: near-miss (await inside a nested function): use-await-nested-function
- modes: experimental.async on: all three tests; off: n/a: rejected earlier with experimental_async (owned by 08-async)
- interactions: n/a
- dynamic: n/a
- branches: element, special element, nested function
- cited by: use-await, use-await-nested-function, use-await-special-element

## use.name.scope

- basic: use-name-scope
- edge: store subscription first part: use-store-name; $derived first part: use-name-derived; prop first part: use-prop-action
- negative: a shadowed outer binding of the same name is not referenced (legacy export_let_unused is emitted for it): use-name-reference-shadowed
- modes: client/server/hydrate: use-name-scope; legacy: use-legacy-each (each context)
- counts as a reference: plain and member names referencing legacy props (no export_let_unused): use-name-reference; each context and snippet parameter shadowing a prop: use-name-reference-shadowed
- interactions: each context, {@const}, snippet parameter: use-name-scope; each with index: use-each-context
- dynamic: n/a: the reference is not re-evaluated (use.not-reapplied)
- branches: each, const, snippet, prop, store, derived
- cited by: use-each-context, use-name-derived, use-name-reference, use-name-reference-shadowed, use-name-scope, use-prop-action, use-store-name

## use.name.member

- basic: use-name-member
- edge: deep member: use-name-member-legacy; store first part: use-store-name; derived first part: use-name-derived
- negative: missing intermediate with ?.: use-name-optional-chain; missing intermediate without ?. throws into the error boundary: use-errors
- modes: runes: use-name-member; legacy: use-name-member-legacy
- interactions: prop object: use-name-optional-chain
- dynamic: n/a
- branches: this value of the call: use-name-member, use-name-member-legacy
- cited by: use-errors, use-name-derived, use-name-member, use-name-member-legacy, use-name-optional-chain, use-store-name

## use.name.optional

- basic: use-name-optional
- edge: `a.b?.c`, `a?.b?.c`, prop object, null prop: use-name-optional-chain; nullish store value: use-store-name
- negative: no error thrown for nullish: use-name-optional
- modes: client/server/hydrate: use-name-optional
- interactions: component prop: use-name-optional-chain
- dynamic: n/a
- branches: present, missing; this value of the call (`a?.b`, `c?.d?.e`): use-name-this
- cited by: use-name-optional, use-name-optional-chain, use-name-this, use-store-name

## use.name.computed

- basic: use-name-computed
- edge: dash and leading digit: use-name-computed; derived first part: use-name-derived
- negative: n/a
- modes: client/server/hydrate: use-name-computed
- interactions: n/a
- dynamic: n/a
- branches: dash, digit; this value of the call (`lib.my-action`, `deep.inner.x-y`): use-name-this
- cited by: use-name-computed, use-name-derived, use-name-this

## use.call

- basic: use-arguments
- edge: explicit undefined parameter (two arguments): use-arguments; void elements: use-void-element; the this value is checked for every name containing `.` or `?.`: plain dotted names (use-name-member, use-name-member-legacy), `?.` and computed parts (use-name-this); for other names it is implementation-defined (Annex E)
- negative: throwing action reference, throwing parameter expression (action not called), throwing action, each handled by an error boundary: use-errors; see also use.nullish, use.not-callable
- modes: client/server/hydrate: use-arguments; dev: use-dev; legacy: use-legacy, use-legacy-each, use-writes-state-legacy; experimental.async: directives-after-await
- interactions: each: use-each-keyed, use-each-context, use-legacy-each; key: use-key-block; snippet: use-in-snippet; if (re-insertion): use-reinsert; svelte:element: use-void-element
- dynamic: re-insertion: use-reinsert; key block: use-key-block; keyed each add: use-each-keyed
- branches: without value, with value: use-arguments; abrupt completion of the reference, of the parameter, of the call: use-errors; this value: use-name-member, use-name-this
- cited by: directives-after-await, use-arguments, use-dev, use-each-context, use-each-keyed, use-errors, use-in-snippet, use-key-block, use-legacy, use-legacy-each, use-name-member-legacy, use-name-this, use-reinsert, use-void-element, use-writes-state-legacy

## use.timing

- basic: use-timing
- edge: svelte:element: order-svelte-element; state written during mount: use-writes-state-legacy
- negative: n/a
- modes: client/server/hydrate: use-timing; legacy: use-writes-state-legacy
- interactions: class:/style: on the same element: use-timing
- dynamic: n/a
- branches: single
- cited by: order-svelte-element, use-timing, use-writes-state-legacy

## use.untracked

- basic: use-untracked
- edge: $effect created inside the action reads state through a getter: use-effect-param-getter
- negative: n/a
- modes: client/server/hydrate: use-untracked
- interactions: component prop change: use-effect-param-getter
- dynamic: use-untracked
- branches: single
- cited by: use-effect-param-getter, use-untracked

## use.not-reapplied

- basic: use-not-reapplied
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: use-not-reapplied
- interactions: n/a
- dynamic: use-not-reapplied
- branches: single
- cited by: use-not-reapplied

## use.nullish

- basic: use-nullish
- edge: null, undefined, missing member, with value: use-nullish; optional chain: use-name-optional-chain; parameter still evaluated once: use-nullish-parameter
- negative: no error: use-nullish
- modes: client/server/hydrate: use-nullish
- interactions: n/a
- dynamic: n/a: the reference is evaluated once
- branches: null, undefined: use-nullish; with parameter expression: use-nullish-parameter
- cited by: use-nullish, use-nullish-parameter

## use.not-callable

- basic: use-not-callable
- edge: String, true, plain object, with and without parameter: use-not-callable-values
- negative: (negative path)
- modes: client/hydrate: use-not-callable; server: n/a: server rendering does not apply it ([[use.server]] / [[attach.server]])
- interactions: svelte:boundary: use-not-callable
- dynamic: n/a
- branches: number, String, Boolean, object
- cited by: use-not-callable, use-not-callable-values

## use.effect-context

- basic: use-effect-context
- edge: effect reading state through a parameter getter: use-effect-param-getter
- negative: n/a
- modes: client/server/hydrate: use-effect-context
- interactions: component props: use-effect-param-getter
- dynamic: re-run and destroy: use-effect-context
- branches: single
- cited by: use-effect-context, use-effect-param-getter

## use.multiple

- basic: use-multiple
- edge: same name twice: use-multiple, use-syntax-forms
- negative: n/a
- modes: client/server/hydrate: use-multiple
- interactions: n/a
- dynamic: destroy of each: use-multiple
- branches: single
- cited by: use-multiple

## use.return.ignored

- basic: use-return-ignored
- edge: null, number, String, object with falsy update/destroy: use-return-ignored
- negative: n/a
- modes: client/server/hydrate: use-return-ignored
- interactions: n/a
- dynamic: parameter change and removal: use-return-ignored
- branches: per value
- cited by: use-return-ignored

## use.update

- basic: use-update
- edge: state written by update: use-update-writes-state
- negative: see use.update.absent; update throws (handled by the error boundary): use-attach-abrupt-teardown
- modes: client/server/hydrate: use-update; dev: use-dev; legacy: use-legacy, use-legacy-mutation
- interactions: component prop: use-prop-action; each item: use-each-context; svelte:element: use-svelte-element-update; key block (no update on the old element): use-key-block; store: use-store-name
- dynamic: use-update
- branches: single
- cited by: use-attach-abrupt-teardown, use-dev, use-each-context, use-key-block, use-legacy, use-legacy-mutation, use-prop-action, use-svelte-element-update, use-update, use-update-same-value, use-update-writes-state

## use.update.comparison

- basic: use-update-comparison
- edge: first re-evaluation equal to the initial value, fresh object: use-update-comparison; same object and same function reference after a first update, NaN to NaN: use-update-same-value
- negative: unchanged primitive after a first update: use-update-comparison (same sum), use-update-same-value (string, NaN), use-update-tracked. (use-legacy-mutation is not a negative of this requirement: `n = n` does not invalidate a legacy binding at all.)
- modes: runes: use-update-comparison, use-update-same-value; legacy: n/a: the comparison is the same, legacy only changes when the parameter is invalidated (legacy.state.*)
- interactions: n/a
- dynamic: use-update-comparison, use-update-same-value (three successive re-evaluations)
- branches: primitive equal, primitive different: use-update-comparison; NaN: use-update-same-value; object (new and same reference), function: use-update-comparison, use-update-same-value
- cited by: use-update-comparison, use-update-same-value, use-update-tracked

## use.update.deep

- basic: use-update-deep
- edge: Array not traversed, function not traversed: use-update-deep; Date, class instance getters, cyclic proxy, EventTarget: use-update-deep-branches
- negative: no update for state held by a plain Array: use-update-deep
- modes: client/server/hydrate: use-update-deep; legacy: n/a: low value: a legacy component can receive a state proxy as a prop or import one from a .svelte.js module, and DeepReadState applies to it in the same way, so a legacy variant would exercise no other branch
- interactions: n/a
- dynamic: use-update-writes-state (mutation and reassignment)
- branches: proxy, object holding proxies, Array, function: use-update-deep; DeepRead branches: use-update-deep-branches
- cited by: use-update-deep, use-update-deep-branches, use-update-writes-state

## use.update.tracked

- basic: use-update-tracked
- edge: n/a
- negative: unchanged primitive: use-update-tracked
- modes: client/server/hydrate: use-update-tracked
- interactions: n/a
- dynamic: use-update-tracked
- branches: object, primitive
- cited by: use-update-tracked

## use.update.absent

- basic: use-update-absent
- edge: update added after the action returns: use-update-absent
- negative: (negative path)
- modes: client/server/hydrate: use-update-absent
- interactions: n/a
- dynamic: parameter object change without update: use-effect-param-getter
- branches: no value, falsy update, late update
- cited by: use-effect-param-getter, use-update-absent

## use.destroy

- basic: use-destroy
- edge: after an outro: use-destroy-after-outro; on special elements: special-elements-teardown
- negative: destroy throws (handled by the error boundary): use-attach-abrupt-teardown
- modes: client/server/hydrate: use-destroy; dev: use-dev; legacy: use-legacy
- interactions: if: use-destroy, use-reinsert; keyed each: use-each-keyed; key: use-key-block; svelte:element nullish tag: use-svelte-element-update; transitions: use-destroy-after-outro; component destruction (child removed, unmount() of a root): destroy-on-component-destruction
- dynamic: use-reinsert, destroy-on-component-destruction
- branches: single
- cited by: destroy-on-component-destruction, special-elements-teardown, use-attach-abrupt-teardown, use-destroy, use-destroy-after-outro, use-dev, use-each-keyed, use-key-block, use-legacy, use-reinsert, use-svelte-element-update

## use.special-elements

- basic: use-special-elements
- edge: n/a
- negative: n/a
- modes: runes: use-special-elements; legacy (listeners on each target): use-special-elements-legacy
- interactions: in a child component inside if: special-elements-teardown
- dynamic: destroy once when the component is removed: special-elements-teardown
- branches: window, document, body (the relative order of the three setups is implementation-defined, Annex E, so the tests compare the calls order-insensitively)
- cited by: special-elements-teardown, use-special-elements, use-special-elements-legacy

## use.svelte-element

- basic: use-svelte-element
- edge: void tag: use-void-element; nullish tag: use-svelte-element-update
- negative: n/a
- modes: client/server/hydrate: use-svelte-element
- interactions: n/a
- dynamic: tag change, parameter change: use-svelte-element-update (the order of destroy on the old element and the call on the new element is not specified, so it is compared order-insensitively)
- branches: single
- cited by: use-svelte-element, use-svelte-element-update, use-void-element

## use.server

- basic: use-server
- edge: store-named action: use-store-name
- negative: throwing reference, parameter and action are not evaluated: use-errors; parameter not evaluated with a nullish reference: use-nullish-parameter
- modes: server: use-server; hydrate after server: use-server
- interactions: n/a
- dynamic: n/a
- branches: single
- cited by: use-errors, use-nullish-parameter, use-server, use-store-name

## use.hydrate

- basic: use-hydrate
- edge: n/a
- negative: n/a
- modes: hydrate: use-hydrate (also every runtime test of this chapter runs in hydrate mode unless restricted)
- interactions: n/a
- dynamic: n/a
- branches: single
- cited by: use-hydrate

## attach.syntax

- basic: attach-syntax-forms
- edge: line terminators, several tags, among attributes: attach-syntax-forms
- negative: see attach.whitespace, attach.fragment
- modes: n/a: compile-time rule; the parser and analysis do not depend on the generate target, dev or the runes mode beyond what is listed
- interactions: element, component, svelte:component, special elements: attach-syntax-forms
- dynamic: n/a
- branches: per host
- cited by: attach-syntax-forms

## attach.whitespace

- basic: attach-missing-whitespace
- edge: no expression: attach-missing-expression
- negative: (negative path)
- modes: n/a: compile-time rule; the parser and analysis do not depend on the generate target, dev or the runes mode beyond what is listed
- interactions: n/a
- dynamic: n/a
- branches: `{@attach(fn)}`, `{@attach}`
- cited by: attach-missing-expression, attach-missing-whitespace

## attach.fragment

- basic: attach-in-fragment
- edge: n/a
- negative: (negative path)
- modes: n/a: compile-time rule; the parser and analysis do not depend on the generate target, dev or the runes mode beyond what is listed
- interactions: n/a
- dynamic: n/a
- branches: single
- cited by: attach-in-fragment

## attach.component.sequence

- basic: attach-component-sequence
- edge: svelte:component: attach-svelte-component-sequence
- negative: near-miss parenthesized: attach-component-sequence-parenthesized
- modes: runes and legacy: attach-component-sequence-legacy
- interactions: n/a
- dynamic: n/a
- branches: component, svelte:component, legacy
- cited by: attach-component-sequence, attach-component-sequence-legacy, attach-component-sequence-parenthesized, attach-svelte-component-sequence

## attach.element.sequence

- basic: attach-element-sequence
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: attach-element-sequence
- interactions: n/a
- dynamic: n/a
- branches: single
- cited by: attach-element-sequence

## attach.await

- basic: attach-await
- edge: on a component: attach-await-component; on svelte:component: attach-await-svelte-component; on svelte:element: attach-await-svelte-element; on svelte:window: attach-await-special-element
- negative: near-miss nested function: attach-await-nested-function
- modes: experimental.async on; off: n/a: rejected earlier with experimental_async (08-async)
- interactions: n/a
- dynamic: n/a
- branches: element, component, svelte:component, svelte:element, special element, nested function
- cited by: attach-await, attach-await-component, attach-await-nested-function, attach-await-special-element, attach-await-svelte-component, attach-await-svelte-element

## attach.call

- basic: attach-call
- edge: void element, written directly and via svelte:element: attach-void-element
- negative: see attach.falsy, attach.not-callable
- modes: client/server/hydrate: attach-call; dev: attach-dev; legacy: attach-legacy; experimental.async: attach-async-in-block, attach-async-component, directives-after-await
- interactions: keyed each: attach-each-keyed; snippet: attach-in-snippet; key: attach-key-block; if: attach-reinsert; boundary: attach-async-component
- dynamic: re-insertion: attach-reinsert, attach-key-block
- branches: single
- cited by: attach-async-component, attach-async-in-block, attach-call, attach-dev, attach-each-keyed, attach-in-snippet, attach-key-block, attach-reinsert, attach-void-element, directives-after-await

## attach.cleanup

- basic: attach-cleanup
- edge: cleanup reads pre-write values: attach-teardown-old-value, attach-async-teardown-old-value; after outro: attach-cleanup-after-outro
- negative: non-callable return: attach.return.ignored; cleanup throws on re-run (handled by the error boundary): use-attach-abrupt-teardown
- modes: client/server/hydrate: attach-cleanup; dev: attach-dev; legacy: attach-legacy-mutated-state; experimental.async: attach-async-teardown-old-value
- interactions: each: attach-each-keyed; snippet: attach-in-snippet; key: attach-key-block; svelte:element: attach-svelte-element-nullish; transitions: attach-cleanup-after-outro; special elements: special-elements-teardown; component destruction (child removed, unmount() of a root, without experimental.async): destroy-on-component-destruction
- dynamic: attach-reinsert, destroy-on-component-destruction
- branches: re-run, destroy
- cited by: attach-async-component, attach-async-teardown-old-value, attach-cleanup, attach-cleanup-after-outro, attach-dev, attach-each-keyed, attach-in-snippet, attach-key-block, attach-legacy-mutated-state, attach-reinsert, attach-svelte-element-nullish, attach-teardown-old-value, destroy-on-component-destruction, special-elements-teardown, use-attach-abrupt-teardown

## attach.return.ignored

- basic: attach-return-ignored
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: attach-return-ignored
- interactions: n/a
- dynamic: attach-return-ignored
- branches: single
- cited by: attach-return-ignored

## attach.falsy

- basic: attach-falsy
- edge: false, undefined, null, 0, 0n, NaN, empty String: attach-falsy; undefined during async hydration: attach-async-hydration
- negative: no error: attach-falsy
- modes: client/server/hydrate: attach-falsy; experimental.async hydrate: attach-async-hydration
- interactions: component: attach-component-falsy-initial
- dynamic: falsy to function: attach-component-falsy-initial, attach-to-falsy
- branches: per falsy value
- cited by: attach-async-hydration, attach-component-falsy-initial, attach-falsy

## attach.not-callable

- basic: attach-not-callable
- edge: number, String, true, BigInt: attach-not-callable-values; under an attachment key: attach-key-not-callable
- negative: (negative path)
- modes: client/hydrate: attach-not-callable; server: n/a: server rendering does not apply it ([[use.server]] / [[attach.server]])
- interactions: svelte:boundary: attach-not-callable, attach-not-callable-update; spread: attach-key-not-callable
- dynamic: expression changes from a function to an object (cleanup of the previous attachment first, then TypeError handled by the boundary): attach-not-callable-update
- branches: object, number, String, Boolean, BigInt
- cited by: attach-key-not-callable, attach-not-callable, attach-not-callable-update, attach-not-callable-values

## attach.change

- basic: attach-change
- edge: change to a truthy non-callable value: attach-not-callable-update
- negative: n/a
- modes: client/server/hydrate: attach-change; legacy: attach-legacy; experimental.async with fork(): attach-fork
- interactions: component: attach-component-update; fork() (held back until commit): attach-fork
- dynamic: attach-change
- branches: single
- cited by: attach-change, attach-effect-context-rerun, attach-fork, attach-not-callable-update

## attach.same

- basic: attach-same
- edge: legacy mutation of the owner object: attach-legacy-mutated-state; keyed each move: attach-each-keyed
- negative: n/a
- modes: runes: attach-same; legacy: attach-legacy-mutated-state
- interactions: each: attach-each-keyed
- dynamic: attach-same
- branches: single
- cited by: attach-legacy-mutated-state, attach-same

## attach.to-falsy

- basic: attach-to-falsy
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: attach-to-falsy; experimental.async with fork(): attach-fork
- interactions: component: attach-component-falsy-initial; fork(): attach-fork
- dynamic: attach-to-falsy, attach-fork
- branches: single
- cited by: attach-fork, attach-to-falsy

## attach.tracking

- basic: attach-tracking
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: attach-tracking; dev: attach-dev; legacy (top-level let reassigned): attach-tracking-legacy
- interactions: key block: attach-key-block; special elements: special-elements-teardown
- dynamic: attach-tracking
- branches: single
- cited by: attach-dev, attach-effect-context-rerun, attach-key-block, attach-tracking, attach-tracking-legacy, special-elements-teardown

## attach.effect-context

- basic: attach-effect-context
- edge: effects of a re-run attachment (attach.tracking) and of a replaced attachment (attach.change) are destroyed before the attachment is called again and do not re-run: attach-effect-context-rerun
- negative: n/a
- modes: client/server/hydrate: attach-effect-context
- interactions: n/a
- dynamic: host removal: attach-effect-context; attachment re-run and replacement: attach-effect-context-rerun
- branches: effect re-runs alone, destroyed with host: attach-effect-context; destroyed with the attachment: attach-effect-context-rerun
- cited by: attach-effect-context, attach-effect-context-rerun

## attach.multiple

- basic: attach-multiple
- edge: same function twice: attach-multiple
- negative: n/a
- modes: client/server/hydrate: attach-multiple
- interactions: n/a
- dynamic: attach-multiple
- branches: single
- cited by: attach-multiple

## attach.legacy

- basic: attach-legacy
- edge: mutated owner object: attach-legacy-mutated-state; tracking of a reassigned top-level variable read by the attachment: attach-tracking-legacy
- negative: n/a
- modes: legacy: attach-legacy (client/server/hydrate)
- interactions: component in a legacy parent: attach-legacy-component; ordering: order-legacy
- dynamic: attach-legacy
- branches: element, component
- cited by: attach-legacy, attach-legacy-component, attach-legacy-mutated-state, attach-tracking-legacy, order-legacy

## attach.special-elements

- basic: attach-special-elements
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: attach-special-elements
- interactions: in a child component inside if: special-elements-teardown
- dynamic: re-run against the same target when state it read changes, cleanup once when the component is removed: special-elements-teardown
- branches: window, document, body
- cited by: attach-special-elements, special-elements-teardown

## attach.svelte-element

- basic: attach-svelte-element
- edge: nullish tag: attach-svelte-element-nullish; void tag: attach-void-element
- negative: n/a
- modes: client/server/hydrate: attach-svelte-element
- interactions: n/a
- dynamic: tag change (cleanup on the old element and call on the new element compared order-insensitively, since their order is not specified): attach-svelte-element; nullish and back: attach-svelte-element-nullish
- branches: single
- cited by: attach-svelte-element, attach-svelte-element-nullish, attach-void-element

## attach.key

- basic: attach-key
- edge: non-callable value: attach-key-not-callable
- negative: not set as an attribute: attach-key
- modes: client/server/hydrate: attach-key
- interactions: through a component prop spread: attach-key-component-spread
- dynamic: see attach.key.update
- branches: single
- cited by: attach-key, attach-key-component-spread, attach-key-not-callable

## attach.key.update

- basic: attach-key-update
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: attach-key-update; experimental.async with fork(): attach-fork
- interactions: component: attach-key-component-spread; fork() (held back until commit): attach-fork
- dynamic: same, different, falsy, missing: attach-key-update
- branches: same, different, falsy, missing
- cited by: attach-fork, attach-key-component-spread, attach-key-update

## attach.key.server

- basic: attach-key
- edge: n/a
- negative: n/a
- modes: server (output and no attachment call, checked through server logs): attach-key, attach-key-component-spread
- interactions: component: attach-key-component-spread
- dynamic: n/a
- branches: single
- cited by: attach-key, attach-key-component-spread

## attach.component.prop

- basic: attach-component-prop
- edge: n/a
- negative: not in Object.keys: attach-component-prop
- modes: client/server/hydrate: attach-component-prop
- interactions: n/a
- dynamic: n/a
- branches: single
- cited by: attach-component-prop

## attach.component.spread

- basic: attach-component-spread
- edge: rest props: attach-component-spread; legacy $$props/$$restProps: attach-component-legacy-spread
- negative: see attach.component.unused
- modes: client/server/hydrate: attach-component-spread; legacy parent: attach-legacy-component; hydrate: attach-hydrate-component; experimental.async: directives-after-await
- interactions: dynamic components: attach-component-dynamic
- dynamic: attach-component-dynamic
- branches: props, rest props, $$props, $$restProps, dynamic component
- cited by: attach-async-hydration, attach-component-dynamic, attach-component-legacy-spread, attach-component-spread, attach-hydrate-component, attach-legacy-component, directives-after-await

## attach.component.update

- basic: attach-component-update
- edge: initially falsy: attach-component-falsy-initial, attach-async-hydration
- negative: n/a
- modes: runes: attach-component-update; legacy: attach-legacy-component
- interactions: n/a
- dynamic: attach-component-update
- branches: different value, falsy value
- cited by: attach-async-hydration, attach-component-falsy-initial, attach-component-update, attach-legacy-component

## attach.component.stable

- basic: attach-component-stable
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: attach-component-stable
- interactions: n/a
- dynamic: attach-component-stable
- branches: single
- cited by: attach-component-stable

## attach.component.unused

- basic: attach-component-unused
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: attach-component-unused
- interactions: n/a
- dynamic: n/a
- branches: single
- cited by: attach-async-hydration, attach-component-unused

## attach.server

- basic: attach-server
- edge: n/a
- negative: expression not evaluated: attach-server
- modes: server: attach-server
- interactions: component: attach-server
- dynamic: n/a
- branches: element, component
- cited by: attach-server

## attach.hydrate

- basic: attach-hydrate
- edge: component spread: attach-hydrate-component; async: attach-async-hydration, attach-async-in-block
- negative: n/a
- modes: hydrate: attach-hydrate
- interactions: components: attach-hydrate-component
- dynamic: n/a
- branches: element, component
- cited by: attach-async-hydration, attach-async-in-block, attach-hydrate, attach-hydrate-component

## class.syntax

- basic: class-syntax-forms
- edge: quoted single expression: class-quoted-value
- negative: see class.name.missing, class.value.invalid
- modes: compile: class-syntax-forms; legacy runtime: class-legacy
- interactions: n/a
- dynamic: n/a
- branches: expression, quoted, white space, shorthand
- cited by: class-quoted-value, class-syntax-forms

## class.shorthand

- basic: class-shorthand
- edge: store: class-shorthand-store; store with spread: class-shorthand-store-spread(-server); derived with spread: class-shorthand-derived-spread-server (expected failure in server mode)
- negative: n/a
- modes: runes: class-shorthand; legacy: class-legacy
- interactions: spread: class-shorthand-store-spread
- dynamic: n/a in class-shorthand (its names are not state); updates of the shorthand value: class-shorthand-store-spread (store), class-legacy
- branches: identifier, store, derived
- cited by: class-legacy, class-shorthand, class-shorthand-derived-spread-server, class-shorthand-store, class-shorthand-store-spread, class-shorthand-store-spread-server

## class.name.verbatim

- basic: class-name-verbatim
- edge: `:` in name with CSS: class-css-special-character
- negative: n/a
- modes: client/server/hydrate: class-name-verbatim
- interactions: n/a
- dynamic: n/a
- branches: case, `:`, `-`, character references
- cited by: class-css-special-character, class-name-verbatim

## class.modifiers

- basic: class-modifiers-ignored
- edge: n/a
- negative: empty name before `|`: class-missing-name-with-modifier
- modes: client/server/hydrate: class-modifiers-ignored
- interactions: n/a
- dynamic: n/a
- branches: single
- cited by: class-modifiers-ignored, class-syntax-forms

## class.sequence

- basic: class-sequence
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: class-sequence
- interactions: n/a
- dynamic: n/a
- branches: single
- cited by: class-sequence

## class.name.missing

- basic: class-missing-name
- edge: class-missing-name-with-modifier
- negative: (negative path)
- modes: n/a: compile-time rule; the parser and analysis do not depend on the generate target, dev or the runes mode beyond what is listed
- interactions: n/a
- dynamic: n/a
- branches: `class:`, `class:|x`
- cited by: class-missing-name, class-missing-name-with-modifier

## class.value.invalid

- basic: class-value-text
- edge: empty quotes: class-value-empty-quotes; `/`: class-value-slash
- negative: text and expression, quoted: class-value-mixed; expression followed by text, unquoted `{x}px`: class-value-unquoted-chunks; two expression chunks, quoted: class-value-two-chunks; unquoted `{x}{y}`: class-value-unquoted-two-chunks; unquoted text `class:a=x`: class-value-unquoted-text
- modes: n/a: compile-time rule; the parser and analysis do not depend on the generate target, dev or the runes mode beyond what is listed
- interactions: n/a
- dynamic: n/a
- branches: near-miss positive: class-quoted-value
- cited by: class-value-empty-quotes, class-value-mixed, class-value-slash, class-value-text, class-value-two-chunks, class-value-unquoted-chunks, class-value-unquoted-text, class-value-unquoted-two-chunks

## class.component

- basic: class-on-component
- edge: svelte:component: class-on-svelte-component; svelte:self (legacy): class-on-svelte-self
- negative: (negative path)
- modes: n/a: compile-time rule; the parser and analysis do not depend on the generate target, dev or the runes mode beyond what is listed
- interactions: n/a
- dynamic: n/a
- branches: component, svelte:component, svelte:self
- cited by: class-on-component, class-on-svelte-component, class-on-svelte-self

## class.css

- basic: class-css-used
- edge: compound selector with the class attribute, escaped `:`: class-css-compound, class-css-special-character
- negative: other names stay unused: class-css-other-name-unused, class-css-compound
- modes: n/a: compile-time analysis (warnings do not depend on generate or dev)
- interactions: n/a
- dynamic: n/a
- branches: used, unused
- cited by: class-css-compound, class-css-other-name-unused, class-css-special-character, class-css-used

## class.truthy

- basic: class-truthy
- edge: true, 1, String, {}, [], -1, false, 0, empty String, null, undefined, NaN, 0n: class-truthy
- negative: n/a
- modes: client/server/hydrate: class-truthy; dev: class-dev; legacy: class-legacy; experimental.async: class-style-await, class-style-await-server
- interactions: each: class-in-each; transitions: class-with-transition; boundary: class-style-await
- dynamic: class-update
- branches: truthy, falsy
- cited by: class-dev, class-in-each, class-legacy, class-style-await, class-style-await-server, class-truthy, class-with-transition

## class.precedence

- basic: class-precedence
- edge: object and array class values: class-precedence; directive before the attribute: class-directive-before-attribute
- negative: n/a
- modes: client/server/hydrate: class-precedence
- interactions: scoped styles: class-scoped-update
- dynamic: class-directive-before-attribute
- branches: removes, adds
- cited by: class-directive-before-attribute, class-precedence, class-scoped-update

## class.set

- basic: class-precedence
- edge: scoping class: class-scoped, class-scoped-update; scoping class with spread attributes: class-scoped-spread; with svelte:element and a static or expression class: class-scoped-svelte-element
- negative: n/a
- modes: client/server/hydrate: class-precedence, class-scoped (server checks active plus one scoping class), class-scoped-spread, class-scoped-svelte-element
- interactions: scoped styles: class-scoped; spread: class-scoped-spread; svelte:element: class-scoped-svelte-element
- dynamic: class-scoped, class-scoped-update, class-scoped-spread (directive and spread class change), class-scoped-svelte-element (tag change)
- branches: single
- cited by: class-precedence, class-scoped, class-scoped-spread, class-scoped-svelte-element, class-scoped-update

## class.update

- basic: class-update
- edge: n/a
- negative: n/a
- modes: runes: class-update; dev: class-dev; legacy: class-legacy
- interactions: each: class-in-each; transitions: class-with-transition; spread: class-spread-class-attribute
- dynamic: condition change, class attribute change: class-update
- branches: condition, attribute
- cited by: class-dev, class-directive-before-attribute, class-in-each, class-legacy, class-scoped-spread, class-scoped-svelte-element, class-scoped-update, class-spread-class-attribute, class-update, class-with-transition, style-svelte-element-update

## class.no-attribute

- basic: class-no-attribute
- edge: spread: class-no-attribute-spread; base with white space (class list only; attribute presence is implementation-defined, Annex E): class-no-attribute
- negative: n/a
- modes: client/server/hydrate: class-no-attribute
- interactions: spread: class-no-attribute-spread
- dynamic: n/a: whether an empty attribute remains after an update is implementation-defined (Annex E)
- branches: with and without class attribute
- cited by: class-no-attribute, class-no-attribute-spread

## class.spread

- basic: class-spread
- edge: empty, null and matching spread class: class-no-attribute-spread
- negative: n/a
- modes: runes: class-spread; legacy: class-legacy; experimental.async: class-style-await
- interactions: store shorthand: class-shorthand-store-spread; class attribute: class-spread-class-attribute; scoping class: class-scoped-spread
- dynamic: class-spread, class-spread-class-attribute
- branches: single
- cited by: class-legacy, class-no-attribute-spread, class-scoped-spread, class-shorthand-store-spread, class-shorthand-store-spread-server, class-spread, class-spread-class-attribute, class-style-await

## class.svg

- basic: class-svg
- edge: MathML: class-mathml
- negative: n/a
- modes: client/server/hydrate: class-svg
- interactions: n/a
- dynamic: class-svg, class-mathml
- branches: SVG, MathML
- cited by: class-mathml, class-svg

## class.svelte-element

- basic: class-svelte-element
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: class-svelte-element
- interactions: scoping class with static and expression class: class-scoped-svelte-element; function-call values: style-svelte-element-update
- dynamic: tag change: class-svelte-element, class-scoped-svelte-element, style-svelte-element-update
- branches: single
- cited by: class-scoped-svelte-element, class-svelte-element, style-svelte-element-update

## class.server

- basic: class-precedence
- edge: empty set: class-no-attribute, class-no-attribute-spread; escaping: class-name-verbatim
- negative: n/a
- modes: server: class-precedence; dev: class-dev; legacy: class-legacy; experimental.async: class-style-await-server
- interactions: spread: class-no-attribute-spread
- dynamic: n/a
- branches: non-empty, empty
- cited by: class-dev, class-legacy, class-no-attribute, class-no-attribute-spread, class-precedence, class-scoped-spread, class-scoped-svelte-element, class-shorthand-derived-spread-server, class-style-await-server

## class.hydrate

- basic: class-update
- edge: server/client mismatch: class-style-hydrate-mismatch
- negative: n/a
- modes: hydrate: class-update; dev: class-dev; legacy: class-legacy
- interactions: n/a
- dynamic: class-update
- branches: single
- cited by: class-dev, class-legacy, class-style-hydrate-mismatch, class-update

## style.syntax

- basic: style-syntax-forms
- edge: n/a
- negative: see style.name.missing, style.modifier.invalid
- modes: compile: style-syntax-forms; legacy runtime: style-legacy
- interactions: n/a
- dynamic: n/a
- branches: per form
- cited by: style-syntax-forms

## style.text-value

- basic: style-text-value
- edge: empty value: style-text-value
- negative: n/a: no directive_invalid_value applies
- modes: runes: style-text-value; legacy: style-legacy, style-legacy-mutation
- interactions: spread: style-text-value-spread
- dynamic: style-text-value-spread, style-precedence-update
- branches: text, unquoted, mixed, empty
- cited by: style-legacy, style-legacy-mutation, style-precedence-update, style-text-value, style-text-value-spread

## style.shorthand

- basic: style-shorthand
- edge: store (CSS name `$color`, value observed through StyleDirectiveString): style-shorthand-store, style-shorthand-store-server (expected failure in server mode); derived: style-shorthand-derived-server (expected failure in server mode)
- negative: n/a
- modes: runes: style-shorthand; legacy: style-legacy; experimental.async: style-async-shorthand
- interactions: each: style-in-each
- dynamic: style-in-each, style-async-shorthand
- branches: identifier, store, derived
- cited by: style-async-shorthand, style-in-each, style-legacy, style-shorthand, style-shorthand-derived-server, style-shorthand-store, style-shorthand-store-server

## style.sequence

- basic: style-sequence
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: style-sequence
- interactions: n/a
- dynamic: n/a
- branches: single
- cited by: style-sequence

## style.name.missing

- basic: style-missing-name
- edge: style-missing-name-with-modifier
- negative: (negative path)
- modes: n/a: compile-time rule; the parser and analysis do not depend on the generate target, dev or the runes mode beyond what is listed
- interactions: n/a
- dynamic: n/a
- branches: `style:`, `style:|important`
- cited by: style-missing-name, style-missing-name-with-modifier

## style.modifier.invalid

- basic: style-modifier-unknown
- edge: empty modifier: style-modifier-empty; important twice: style-modifier-twice
- negative: near-miss `|important`: style-important
- modes: n/a: compile-time rule; the parser and analysis do not depend on the generate target, dev or the runes mode beyond what is listed
- interactions: n/a
- dynamic: n/a
- branches: unknown, empty, two
- cited by: style-modifier-empty, style-modifier-twice, style-modifier-unknown

## style.component

- basic: style-on-component
- edge: svelte:component: style-on-svelte-component; svelte:self (legacy): style-on-svelte-self
- negative: (negative path)
- modes: n/a: compile-time rule; the parser and analysis do not depend on the generate target, dev or the runes mode beyond what is listed
- interactions: n/a
- dynamic: n/a
- branches: component, svelte:component, svelte:self
- cited by: style-on-component, style-on-svelte-component, style-on-svelte-self

## style.duplicate

- basic: style-duplicate-modifier
- edge: shorthand: style-duplicate-shorthand
- negative: near-miss case difference: style-duplicate-case
- modes: n/a: compile-time rule; the parser and analysis do not depend on the generate target, dev or the runes mode beyond what is listed
- interactions: n/a
- dynamic: n/a
- branches: modifier, shorthand, case
- cited by: style-duplicate-case, style-duplicate-modifier, style-duplicate-shorthand

## style.css

- basic: style-css-used
- edge: n/a
- negative: style-css-unused-without-directive
- modes: n/a: compile-time analysis
- interactions: n/a
- dynamic: n/a
- branches: used, unused
- cited by: style-css-unused-without-directive, style-css-used

## style.set

- basic: style-set
- edge: number values, NaN and false for custom properties: style-falsy-custom-property
- negative: n/a
- modes: client/server/hydrate: style-set; dev: style-dev; legacy: style-legacy; experimental.async: class-style-await, class-style-await-server, style-async-shorthand
- interactions: each: style-in-each; boundary: class-style-await
- dynamic: style-update
- branches: single
- cited by: class-style-await, class-style-await-server, style-async-shorthand, style-dev, style-falsy-custom-property, style-in-each, style-legacy, style-null-style-attribute, style-set

## style.absent

- basic: style-absent
- edge: empty String, undefined, null, 0, false, NaN: style-absent, style-falsy-custom-property
- negative: n/a
- modes: runes: style-absent; dev: style-dev; legacy: style-legacy
- interactions: n/a
- dynamic: set to absent: style-absent, style-dev, style-legacy
- branches: undefined, null, empty String
- cited by: style-absent, style-dev, style-falsy-custom-property, style-legacy, style-precedence-declaration-list

## style.important

- basic: style-important
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: style-important; dev: style-dev
- interactions: spread attribute: style-important-spread (expected failure on the server: reference defect, Annex F)
- dynamic: style-important-update
- branches: single
- cited by: style-dev, style-important, style-important-spread, style-important-update

## style.custom-property

- basic: style-custom-property
- edge: falsy values: style-falsy-custom-property; value with quotes that would break out of the attribute if not escaped, on the server, on mount and after a client update: style-custom-property-escape-update
- negative: n/a
- modes: runes: style-custom-property; legacy: style-legacy
- interactions: n/a
- dynamic: style-legacy, style-custom-property-escape-update
- branches: single
- cited by: style-custom-property, style-custom-property-escape-update, style-legacy

## style.name.case

- basic: style-name-case
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: style-name-case
- interactions: n/a
- dynamic: n/a
- branches: single
- cited by: style-name-case

## style.precedence

- basic: style-precedence
- edge: a comment with a line feed before the declaration: style-precedence-comment-line-feed (expected failure: reference defect, Annex F); !important declarations, absent directive: style-precedence; directive before the attribute: style-precedence-update; a property repeated in the attribute: style-precedence-declaration-list; base property names in another case (discarded) and a custom property differing only in case (kept): style-precedence-case
- negative: n/a
- modes: client/server/hydrate: style-precedence; dev: style-dev
- interactions: spread: style-spread-and-attribute
- dynamic: style-precedence-update, style-spread-and-attribute, style-precedence-declaration-list, style-precedence-case (directive becomes absent: the base declaration in another case stays discarded)
- branches: StyleDeclarations step 3.a lowercase conversion and -- exception: style-precedence-case; step 3.b kept/discarded: style-precedence, style-precedence-declaration-list
- cited by: style-dev, style-precedence, style-precedence-case, style-precedence-declaration-list, style-precedence-update, style-spread-and-attribute

## style.update

- basic: style-update
- edge: n/a
- negative: n/a
- modes: runes: style-update; legacy: style-legacy, style-legacy-mutation; experimental.async: style-async-shorthand
- interactions: each: style-in-each; spread: style-text-value-spread
- dynamic: style-update
- branches: directive change, attribute change
- cited by: style-async-shorthand, style-important-update, style-in-each, style-legacy, style-legacy-mutation, style-precedence-case, style-precedence-declaration-list, style-precedence-update, style-spread-and-attribute, style-svelte-element-update, style-text-value-spread, style-update, style-custom-property-escape-update

## style.no-attribute

- basic: style-no-attribute
- edge: empty, undefined, null custom properties: style-falsy-custom-property; null style attribute: style-null-style-attribute
- negative: n/a
- modes: client/server/hydrate: style-no-attribute
- interactions: spread: style-spread-and-attribute
- dynamic: n/a: whether an empty attribute remains after an update is implementation-defined (Annex E)
- branches: with and without style attribute
- cited by: style-falsy-custom-property, style-no-attribute, style-null-style-attribute, style-spread-and-attribute

## style.spread

- basic: style-spread
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: style-spread; experimental.async: class-style-await
- interactions: style attribute and spread: style-spread-and-attribute; text value: style-text-value-spread
- dynamic: style-spread, style-spread-and-attribute
- branches: single
- cited by: class-style-await, style-spread, style-spread-and-attribute, style-text-value-spread

## style.svelte-element

- basic: style-svelte-element
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: style-svelte-element
- interactions: n/a
- dynamic: tag change and function-call values: style-svelte-element-update
- branches: single
- cited by: style-svelte-element, style-svelte-element-update

## style.server

- basic: style-precedence
- edge: escaping: style-server-escaping, style-custom-property-escape-update; no declaration: style-no-attribute
- negative: n/a
- modes: server: style-precedence; dev: style-dev; legacy: style-legacy; experimental.async: class-style-await-server, style-async-shorthand
- interactions: n/a
- dynamic: n/a
- branches: with, without declarations
- cited by: class-style-await-server, style-async-shorthand, style-dev, style-falsy-custom-property, style-important-update, style-legacy, style-no-attribute, style-null-style-attribute, style-precedence, style-precedence-case, style-precedence-declaration-list, style-server-escaping, style-custom-property-escape-update, style-shorthand-derived-server, style-shorthand-store-server

## style.hydrate

- basic: style-update
- edge: server/client mismatch: class-style-hydrate-mismatch
- negative: n/a
- modes: hydrate: style-update; dev: style-dev; legacy: style-legacy
- interactions: n/a
- dynamic: style-update
- branches: single
- cited by: class-style-hydrate-mismatch, style-dev, style-legacy, style-precedence-declaration-list, style-update

## use.order.element

- basic: order-element
- edge: n/a
- negative: n/a
- modes: runes: order-element; legacy: order-legacy, use-legacy
- interactions: each: order-each
- dynamic: n/a
- branches: single
- cited by: order-each, order-element, order-legacy, use-legacy

## use.order.tree

- basic: order-tree
- edge: n/a
- negative: n/a
- modes: runes: order-tree; legacy: order-legacy
- interactions: if, component: order-tree; each: order-each; if block, plain sibling and elements nested in each items: order-tree-blocks; snippet: use-in-snippet
- dynamic: later flush, creation order: order-tree-later-flush
- branches: nested, siblings
- cited by: order-each, order-legacy, order-tree, order-tree-blocks, use-each-keyed, use-in-snippet

## use.order.effects

- basic: order-effects
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: order-effects; legacy: n/a: low value: a legacy host element can contain a runes child component whose $effect runs, and use.order.effects governs that case in the same way as in runes mode (the child's effects are ordered by the child's own mode), so a legacy variant would exercise no other branch
- interactions: child component: order-effects
- dynamic: n/a
- branches: pre, child, top-level
- cited by: order-effects

## use.order.svelte-element

- basic: order-svelte-element
- edge: n/a
- negative: n/a
- modes: client/server/hydrate: order-svelte-element
- interactions: child component: order-svelte-element
- dynamic: tag change: order-svelte-element
- branches: mount, tag change
- cited by: order-svelte-element

## use.order.destroy

- basic: order-destroy
- edge: after an outro: attach-cleanup-after-outro, use-destroy-after-outro
- negative: n/a
- modes: runes: order-destroy; legacy: order-legacy
- interactions: each: order-each; transitions: attach-cleanup-after-outro
- dynamic: several blocks remove elements in one flush: order-destroy-several-blocks
- branches: single
- cited by: attach-cleanup-after-outro, order-destroy, order-each, order-legacy

## Reference test samples

Samples of `sveltejs/svelte/packages/svelte/tests` in the scope of this chapter, and where their observable behavior is tested.

Ported (rewritten in the harness format):

- runtime-runes: action-context (use-update, use-destroy), action-sequence (order-tree), action-state-arg (use-update-writes-state), action-state-arg-deep (use-effect-param-getter), action-void-element (use-void-element), async-action-blockers and async-attach-blockers (directives-after-await), async-attach-hydration-mismatch (attach-async-hydration), async-attach-teardown-old-value (attach-async-teardown-old-value), async-attachment (attach-async-component), async-attachment-in-block (attach-async-in-block), async-class-directive (class-style-await), async-style-after-await (style-async-shorthand), attach-teardown-old-value (attach-teardown-old-value), attachment-basic (attach-call), attachment-component (attach-component-update), attachment-component-falsy (attach-component-falsy-initial), attachment-component-spread (attach-key-component-spread), attachment-reactive (attach-tracking), attachment-spread (attach-key), attachment-spread-stable (attach-component-stable), attachment-svelte-element (attach-svelte-element), class-directive (class-scoped-update), style-directive-mutations (style-precedence-declaration-list), attribute-spread-reactivitiy (style-svelte-element-update), svelte-element-css-hash (class-scoped-svelte-element), directive-name-optional-chaining (use-name-optional-chain, use-store-name), directives (use-timing, style-set, class-truthy), directives-with-member-access (use-name-derived), dynamic-attribute-and-attribute-directive and -2 (class-directive-before-attribute, style-precedence-update), dynamic-spread-and-attribute-directive (class-spread-class-attribute), nullish-actions (use-nullish), store-directive (use-store-name), async-fork-attributes (attach-fork; its plain `style` spread part belongs to 02-markup), lifecycle-render-order-for-children-6 (order-tree-blocks).
- runtime-legacy: action, action-function, action-ternary-template, action-receives-element-mounted (use-legacy, use-timing), action-body and action-document (use-special-elements-legacy), action-component (use-prop-action), action-custom-event-handler* (use-legacy-each, use-each-context), action-object and action-object-deep (use-name-member-legacy), action-this (use-writes-state-legacy), action-update (use-legacy), attachment-in-mutated-state (attach-legacy-mutated-state), class-boolean, class-helper, class-shortcut, class-shortcut-with-class, class-with-attribute, class-with-dynamic-attribute, class-with-dynamic-attribute-and-spread (class-legacy), class-in-each (class-in-each), class-shortcut-with-transition (class-with-transition), class-with-spread-and-bind (class-spread), spread-element-class (class-scoped-spread), deconflict-contextual-action (use-name-scope), dynamic-element-action-update (use-svelte-element-update), dynamic-element-class-directive (class-svelte-element), each-block-keyed-component-action (use-each-keyed), inline-style-become-undefined, inline-style-directive, inline-style-directive-css-vars, inline-style-directive-dynamic, inline-style-directive-multiple, inline-style-directive-shorthand, inline-style-directive-shorthand-declaration-only, inline-style-directive-string, inline-style-directive-string-variable, inline-style-directive-string-variable-kebab-case (style-legacy), inline-style-directive-update-object-property (style-legacy-mutation), inline-style-directive-and-style-attr(-merged) (style-precedence), inline-style-directive-falsy-value (style-falsy-custom-property), inline-style-directive-null-style (style-null-style-attribute), inline-style-directive-spread, inline-style-directive-spread-dynamic (style-spread), inline-style-directive-spread-and-attr(-empty) (style-spread-and-attribute), inline-style-directive-escape (style-custom-property-escape-update, rewritten in runes mode with a button instead of a component export).
- runtime-browser: inline-style-directive-important (style-important-update), inline-style-directive-precedence (style-precedence-update), inline-style-directive-update-with-spread (style-text-value-spread).
- validator: action-on-component (use-on-component), component-invalid-style-directive (style-on-component), style-directive-modifiers-invalid (style-modifier-unknown), style-directive-valid-reference (style-legacy).
- compiler-errors: empty-directive-name (use-missing-name).
- css: class-directive (class-css-compound), directive-special-character (class-css-special-character).
- server-side-rendering: async-directive-with-spreading (class-style-await-server).

Not ported:

- runtime-runes class-directive-memoize, style-directive-memoize: n/a: they count evaluations of directive values, which is implementation-defined (Annex E).
- runtime-runes class-directive-mutations: n/a: it counts DOM mutations made by hydration; the class set it checks is covered by class-update and class-spread.
- runtime-runes attachment-from-action: n/a: `fromAction` belongs to `svelte/attachments` (21-stdlib-motion, `lib.attachments.`).
- runtime-runes flush-sync-inside-attachment, event-cleanup-before-attachment: n/a: they test `flushSync` and event delegation (07-reactivity, 12-events), not attachments.
- runtime-runes dynamic-style-attr, empty-class-attribute-template, style-update; runtime-legacy inline-style-important, inline-style-optimisation-bailout: n/a: `style`/`class` attributes without directives (02-markup).
- runtime-legacy apply-directives-in-order(-2): n/a: order of event listeners registered by `on:`, `bind:` and actions (12-events, Annex B).
- runtime-legacy action-update-before-destroy, prop-not-action, spread-reuse-levels; validator directive-non-expression; server-side-rendering directives: n/a: they contain no action, attachment, `class:` or `style:` directive (lifecycle, props, legacy `on:`).

Covered by tests of other chapters (not ported here):

- runtime-runes event-spread-timing: an action sees the event attributes already attached on an element with a spread (use.timing); covered by 12-events/attach-before-actions-spread.
- runtime-legacy store-invalidation-while-update-1 and -2: a legacy action whose update writes a store; store invalidation while a legacy component updates is deferred by 03-scoping to Annex B (91-legacy).
- compiler-errors attribute-unique-class, attribute-unique-style: covered by 02-markup/attr-duplicate-class-directive and 02-markup/attr-duplicate-style-directive (and style-duplicate-modifier here). validator attribute-unique-allowed: an attribute, a `style:` and a `class:` directive with the same name are not duplicates; covered by 02-markup/attr-duplicate-near-miss.
- css attribute-selector-matches-derictive: `[class]` and `[style]` selectors match elements with `class:` and `style:` directives; covered by 17-styling/analysis-attribute-class-style-directive (and style-css-used here).
- runtime-runes error-boundary-23: covered by 16-special-elements/boundary-failed-attachment-context.
- runtime-runes effect-untrack-teardown: covered by 05-derived-effects/effect-teardown-reads-not-tracked-loop.
