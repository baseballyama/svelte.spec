# Facet checklist: 15-components

For each requirement of `spec/15-components`, the facets that apply and the tests that cover them, or `n/a` with the reason. Modes: runtime tests run in `client`, `server` and `hydrate` unless the test restricts them (client-only tests are those that exercise behavior from an event handler, an effect or `mount`, which do not exist on the server); `dev` means `compileOptions.dev: true`, otherwise production. Facets handled globally:

- **dev and prod**: runtime tests run in production by default. Development variants exist where the reference has a different code path (the omitted component context of `sec-currentcomponentcontext`: `context-alias-set-dev`, `lifecycle-alias-call-dev`; lifecycle order: `ondestroy-order-dev`; exports binding: `bind-export-name` vs `bind-export-name-prod`; double unmount: `unmount-double` vs `unmount-double-prod`).
- **runes and legacy**: the chapter specifies runes mode; legacy differences are in Annex B. Legacy facets that the chapter states explicitly are tested here (early errors in legacy mode, static component elements, context functions in a legacy component).
- **experimental.async**: only `context.set.after-init` and the restoration of context after top-level awaits depend on it. Without the option, the check of `setContext` is implementation-defined (Annex E), so it is not tested.
- **diagnostic codes inside `test()`**: the message wording of runtime errors is implementation-defined (Annex E), so tests do not read codes from messages below the reference level. Where possible the error escapes (event handler, effect, derived, unhandled rejection) and `runtimeError` lets the harness read the code with `adapter.errorCode`; `context-outside-module-script` reads the message only when `level === 'reference'` and otherwise only requires that each call throws.

## Component elements (`01-component-elements.md`)

### component.syntax
- self-closing and with content: `syntax-self-closing`, `syntax-nested-same-name`
- `/` not followed by `>`: `syntax-self-closing-space`
- nested elements with the same name: `syntax-nested-same-name`
- start tag cut off by the end of input, after the name and after an attribute (`unexpected_eof`, `markup.error.unexpected-eof`): `syntax-start-tag-eof-name`, `syntax-start-tag-eof-attribute`

### component.syntax.end-tag
- case mismatch: `syntax-end-tag-mismatch`
- dotted name, case mismatch in a later part: `syntax-end-tag-dotted-mismatch`
- dotted name closed by its root identifier only: `syntax-end-tag-dotted-partial`
- positive (exact repetition, nested): `syntax-nested-same-name`

### component.syntax.no-implicit-close
- end tag of the enclosing element while the component is open: `syntax-end-tag-regular-element`
- end tag of the component closes inner regular elements: `syntax-closes-inner-element`

### component.syntax.unclosed
- EOF inside a component element: `syntax-unclosed`

### component.directive.invalid
- one test per directive: `directive-class`, `directive-style`, `directive-use`, `directive-transition`, `directive-in`, `directive-out`, `directive-animate`
- legacy mode: `directive-class-legacy`
- near miss (bind:, on:, let:, attributes, spread, attach allowed): `directive-allowed-ok`, `on-modifier-once-ok`

### component.on.modifiers
- modifier other than once (runes, legacy): `on-modifier-invalid`, `on-modifier-invalid-legacy`
- once plus another modifier: `on-modifier-once-and-other`
- near miss, once alone: `on-modifier-once-ok`

### component.attr.sequence-expression
- unquoted, quoted (runes): `attr-sequence-expression`, `attr-sequence-expression-quoted`
- unquoted value of several chunks (runes): `attr-unquoted-sequence`
- near miss, parenthesized: `attr-sequence-parenthesized-ok`, `directive-allowed-ok`
- legacy mode, neither is an error: `attr-sequence-legacy-ok`, `attr-unquoted-sequence-legacy-ok`

### component.attr.sequence-expression.attach
- runes and legacy: `attach-sequence-expression`, `attach-sequence-legacy`
- near miss, parenthesized (runes, legacy): `attr-sequence-parenthesized-ok`, `attach-sequence-legacy-parenthesized-ok`

### component.attr.duplicate
- two attributes, shorthand and attribute: `attr-duplicate-plain`, `attr-duplicate-shorthand`
- separated by a spread: `attr-duplicate-across-spread`
- attribute and bind:: `attr-duplicate-bind`
- two CSS custom properties: `attr-duplicate-custom-property`
- legacy mode: `attr-duplicate-legacy`
- near miss, names that differ in case: `attr-name-case-distinct`

### component.name.capitalized
- non-ASCII uppercase first letter: `name-capitalized-unicode`
- `$` in the name, `$` file names: `name-dollar`

### component.name.dotted
- namespace import, depth 3: `name-dotted-namespace`
- lowercase root (local object): `name-dotted-lowercase`
- reactive object (dynamic): `dynamic-member`
- in a keyed each block, reordered: `name-dotted-keyed-each`

### component.name.evaluation
- import namespace member: `name-dotted-namespace`
- template declarations (await value): `dynamic-await-value`; each item, `{@const}`, snippet parameter: `dynamic-each-item`, `dynamic-template-bindings`

### component.name.unresolved
- existing global: `name-global`
- no such global, ReferenceError (client and hydrate): `name-unresolved`
- no such global, ReferenceError (server, through `render` from `svelte/server`): `name-unresolved-ssr`

### component.dynamic.static
- plain `let` reassigned (and `non_reactive_update`): `dynamic-static-let`
- import, function or class bindings: n/a (they cannot be reassigned observably)

### component.dynamic.legacy
- reassigned top-level variable in legacy mode: `dynamic-legacy-static`

## Passing props (`02-props.md`)

### component.props.attribute-value
- every value form (valueless, text, expression, mixed, null/undefined chunks, character references): `props-attribute-values`
- quote characters inside a single-quoted value, `&quot;`: `props-attribute-single-quoted`

### component.props.quoted-single-expression
- object passed unconverted: `props-attribute-values`

### component.props.names
- case, `class`, `style`, `data-*`, `aria-*`: `props-names`, `attr-name-case-distinct`
- `on*` callback prop: `props-event-attribute`

### component.props.order
- attribute vs spread vs attribute, spread vs spread, key order: `props-spread-precedence`, `props-attribute-values`
- snippet and children after spreads: `snippet-shadowing-spread-ok`, `children-spread-content`

### component.props.spread
- static object, reactive object (add, delete, replace), null/undefined: `props-spread-static`, `props-spread-reactive`, `props-spread-nullish`
- `in` with undefined values: `props-in-operator`
- accessor property read when the prop is first read, not when the props object is created (the read-time sentence of the requirement; client and server): `props-spread-getter-read-time`
- inherited, Symbol-keyed, callable and primitive spreads: n/a (Annex E)

### component.props.live
- attribute, spread, after a dynamic switch: `props-live`, `props-spread-reactive`, `dynamic-props-update`, `dynamic-switch-props`

### component.props.custom-properties
- not passed as a prop: `props-css-custom-property`

### component.props.snippets
- named snippet, explicit children snippet: `children-named-snippets`, `children-explicit-snippet`
- nested snippet is not a prop: `children-nested-snippet-not-prop`
- `in` on a snippet prop: `props-in-operator`

### component.props.children
- content, live, rendered twice: `children-content`, `children-render-twice`
- text next to text of the child: `children-text-adjacent`
- `&nbsp;` is content: `children-nbsp-content`

### component.props.children-absent
- white space only, self-closing: `children-whitespace-only`, `children-content`
- comments only, character references to white space: `children-comment-only`
- `in` is false: `props-in-operator`

### component.props.children-preserve-whitespace
- white space passed as children: `children-preserve-whitespace`
- overrides a children snippet: `children-preserve-whitespace-override`

### component.props.children-attribute
- attribute wins over content: `children-attribute-and-content`
- spread `children` is overridden by content: `children-spread-content`

## Component instances (`03-instantiation.md`)

### component.instance.in-place
- no wrapper: `syntax-self-closing`

### component.instance.order
- script, pre effects, template, siblings: `instance-order`, `instance-effects-order-update`
- server order: `instance-order`

### component.instance.effects-order
- after instantiation, siblings in document order: `instance-order`
- after a state change re-runs them: `instance-effects-order-update`

### component.instance.independent
- two elements, same component: `instance-independent`
- re-inserted element has fresh state: `instance-reinsert-fresh`

### component.instance.destroy
- if block: `instance-destroy`
- keyed each removal of one item: `instance-each-remove`
- remove and re-insert: `instance-reinsert-fresh`

### component.instance.exports-object
- object without exports, distinct per instance: `bind-this-no-exports`

### component.recursive
- self import: `recursive-self-import`

### component.function.wrapper
- as the component of an element: `function-wrapper-element`
- with mount, context visible: `function-wrapper-mount`, `create-context-wrapper-attach`

### component.dynamic.reactive
- `$state`, `$derived`, prop, member, each item, `{@const}`, snippet parameter, await value: `dynamic-state`, `dynamic-derived`, `dynamic-prop`, `dynamic-member`, `dynamic-each-item`, `dynamic-template-bindings`, `dynamic-await-value` (the latter also shows, by the lifecycle log of a sibling in the kept then branch, that the component element itself switches)

### component.dynamic.switch
- destroy old, create new, logs: `dynamic-state`
- same props, fresh state: `dynamic-switch-props`
- outros of the old branch (global, local): `dynamic-outro`, `dynamic-outro-local`

### component.dynamic.nullish
- initial null: `dynamic-nullish-initial`
- null and undefined after a component, then a component again: `dynamic-state`

### component.dynamic.same
- same value assigned again: `dynamic-same-value`
- props update in place: `dynamic-props-update`
- dotted name in a reordered keyed each: `name-dotted-keyed-each`

### component.bind.this.dynamic
- after a switch: `bind-this-dynamic`

### component.bind.export
- dev and prod: `bind-export-name`, `bind-export-name-prod`

### component.dynamic.server
- evaluated once: `dynamic-server-once` (expected failure: reference defect, Annex F)
- nullish on the server: `dynamic-nullish-initial`
- non-nullish value: server mode of `dynamic-state`, `dynamic-derived`, `dynamic-member`

## Context (`04-context.md`)

### context.set, context.get, context.get.missing, context.set.returns
- basic: `context-basic`
- legacy mode: `context-legacy-mode`
- after two top-level awaits (all modes; the restoration itself is `async.script.context-restored`, owned by 08-async): `context-get-after-two-awaits`
- through an alias (prod is an expected failure; dev passes): `context-alias-set-no-leak`, `context-alias-set-dev`

### context.get.nearest, context.set.own-component
- nearest ancestor, own value after set: `context-nearest`
- override of an inherited key: `context-all-override-order`

### context.set.no-effect-on-ancestors
- parent, siblings: `context-nearest`, `context-siblings-isolated`
- alias call: `context-alias-set-no-leak`, `context-alias-set-dev`

### context.key
- object identity, `1` vs `"1"`, NaN: `context-key-identity`

### context.has
- set to undefined, unset: `context-has-all`
- legacy mode: `context-legacy-mode`

### context.all
- inherited then own: `context-has-all`
- order with overrides at several levels: `context-all-override-order`

### context.parent.render-tree, context.snippet-content
- slotted content, children snippet, re-evaluation: `context-slotted`, `context-snippet-content`

### context.in-reaction
- effect: `context-in-effect`
- derived, recomputed: `context-in-derived`
- snippet expression re-evaluated: `context-snippet-content`

### context.outside
- each function from an event handler: `context-outside-get`, `context-outside-set`, `context-outside-has`, `context-outside-all`
- module script (client and server), createContext functions: `context-outside-module-script`
- after an `await` in a function: `context-outside-after-await`
- in a microtask queued after a top-level await, once that part of the instance script has run (client and server): `context-outside-after-awaits-microtask`

### context.set.after-init
- effect, derived (async mode): `context-set-in-effect-async`, `context-set-in-derived-async`
- after a top-level await: owned by `08-async` (`async.script.set-context`)
- without async mode: n/a (Annex E)

### context.create, context.create.key, context.create.set, context.create.get, context.create.has, context.create.missing
- basic: `create-context-basic`
- distinct keys: `create-context-distinct`, `create-context-wrapper-attach`
- missing (client and server): `create-context-missing`
- set through a wrapper mounted from an attachment: `create-context-wrapper-attach`

### context.mount-option
- mount: `context-mount-option`
- only the given entries, not those of the component whose context is current: `context-render-option-ssr` (render on the server, called during initialization), `mount-context-option-excludes-parent` (mount in an onMount callback, client and hydrate)

### context.mount-isolation
- wrapper around mount: `function-wrapper-mount`

## Lifecycle (`05-lifecycle.md`)

### lifecycle.during-init
- other module: `onmount-external-module`
- local alias of an import (prod: expected failure, dev): `lifecycle-alias-call-ondestroy`, `lifecycle-alias-call-dev`
- tagged template whose tag is an import: `lifecycle-tagged-template-call` (fails against the reference in production in the client and hydrate modes, same defect as `sec-annex-f-context-omitted`; listed in the expected failures)

### lifecycle.outside
- onMount, onDestroy, beforeUpdate, afterUpdate in an event handler: `onmount-outside`, `ondestroy-outside`, `before-update-outside`, `after-update-outside`

### lifecycle.onmount.timing, lifecycle.onmount.order
- DOM connected, children first, siblings in order: `onmount-timing`
- parent onMount that recreates the child: `onmount-cleanup-reads-state`

### lifecycle.onmount.effect
- interleaved with `$effect`: `onmount-effect-order`

### lifecycle.onmount.untracked
- reads state, runs once: `onmount-once`

### lifecycle.onmount.cleanup
- function, other value, async function: `onmount-cleanup`, `onmount-async`
- cleanup reads current state: `onmount-cleanup-reads-state`

### lifecycle.ondestroy, lifecycle.ondestroy.order
- order (prod, dev): `ondestroy-order`, `ondestroy-order-dev`

### lifecycle.ondestroy.after-removal
- nodes removed first: `ondestroy-after-removal`

### lifecycle.onmount.server, lifecycle.ondestroy.server
- `onmount-timing` (server), `ondestroy-server`, `onmount-external-module` (server)

### lifecycle.legacy-only
- beforeUpdate, afterUpdate in runes mode (client throws, server does nothing): `before-update-runes`, `after-update-runes`

## Mounting (`06-mount.md`)

### component.mount.target, component.mount.anchor
- append, existing children kept: `mount-target-append`
- anchor: `mount-anchor`

### component.mount.props
- default empty props: `mount-props-default`
- state proxy, changed, added and removed properties: `mount-props-state`, `mount-props-state-added`

### component.mount.context, component.mount.context-parent
- option: `context-mount-option`
- onMount and event handler: `mount-context-parent`
- effect and attachment: `mount-context-parent-effect`
- initialization (client only: mount is unavailable during server rendering): `mount-context-parent-init`
- `use:` action: `mount-context-parent-action`
- with a context option: `mount-context-option-excludes-parent`

### component.mount.intro
- default, `intro: false`: `mount-intro`, `mount-intro-false`

### component.mount.returns
- exports object: `mount-returns-exports`, `bind-this-exports`

### component.mount.effects-deferred
- onMount, actions: `onmount-flush`, `mount-actions-deferred`

### component.mount.server
- mount, hydrate, unmount on the server: `server-mount-unavailable`, `server-hydrate-unavailable`, `server-unmount-unavailable`

### component.unmount, component.unmount.promise, component.unmount.no-residue
- synchronous removal, promise already resolved when returned (its reaction runs before a microtask queued after it): `unmount-removes`
- repeated mount and unmount leave no nodes: `mount-unmount-many`

### component.unmount.outro, component.unmount.outro-none
- global and local outros: `unmount-outro`, `unmount-outro-local`
- no transitions, synchronous: `unmount-outro-none-sync`

### component.unmount.not-mounted
- second unmount (dev warning, prod silent), unknown value: `unmount-double`, `unmount-double-prod`, `unmount-unknown`
- the returned promise is already resolved: `unmount-double`, `unmount-double-prod`

## Mutation testing gaps (Annex G)

- `src/internal/server/index.js:198:8` (accessor properties of a spread, server): `props-spread-getter-read-time`.
- `src/internal/server/renderer.js:262:6` (restoring the previous context after a sibling async step, server): `context-outside-after-awaits-microtask`. Checked by hand against the mutant (the call removed in a copy of the package): the server mode fails with `no error` instead of `threw`. `context-get-after-awaits-ssr`, now `context-get-after-two-awaits`, does not kill it (each thunk sets its own context) and is no longer claimed.
- `src/internal/server/renderer.js:302:25` (`setContext` in a child renderer): n/a, low confidence; every component instance pushes a context of its own on the server, so the inherited flag is not reached by a `setContext` call during initialization.
