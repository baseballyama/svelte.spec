# Facet checklist: 11-bindings

For every requirement of `spec/11-bindings`, the facets that apply to it and the tests that cover them (directory names under this folder), or `n/a` with the reason. Facet kinds: positive, boundary, negative (error/warning and its near miss), mode (client/server/hydrate, dev/prod, runes/legacy, async), interaction (blocks, components, spread, other directives), dynamic (update after mount, removal, re-insertion), algorithm branch.

Runtime tests run in client, server and hydrate unless their `modes` say otherwise; a runtime test without `runtimeWarnings` also asserts that no runtime warning is emitted. Tests run in production mode unless `compileOptions.dev` is set.

## Syntax (01-bind-directive)

- `bind.syntax.value`
  - whitespace around `=` and inside braces: directive-whitespace
  - every accepted form compiles and runs: input-value-two-way, directive-quoted-runtime
- `bind.syntax.shorthand`
  - element: input-value-two-way
  - component: shorthand-component
- `bind.syntax.quoted`
  - compile: directive-quoted-expression
  - runtime two-way: directive-quoted-runtime
  - quoted value with extra text (negative): see `bind.early.text-value`
- `bind.syntax.modifiers`
  - element, several modifiers: modifiers-ignored
  - component: modifiers-component
  - empty name before a modifier: directive-missing-name-modifier
- `bind.syntax.ts-erasure`
  - `as`, `!`, `satisfies`, angle-bracket, on the whole expression and on parts: ts-erasure
  - component prop binding: ts-erasure-component

## Early errors (01-bind-directive)

- `bind.early.missing-name`: directive-missing-name, directive-missing-name-no-value, directive-missing-name-modifier
- `bind.early.text-value`
  - unquoted text: directive-text-value
  - `/` before `>`: directive-slash-value
  - empty quoted: directive-empty-quoted-value
  - text and expression: directive-text-and-expression-value
  - near miss (one expression tag in quotes): directive-quoted-expression
- `bind.early.duplicate`
  - two bindings: duplicate-binding; on svelte:element: duplicate-svelte-element
  - binding and attribute, both orders: duplicate-with-attribute, duplicate-with-attribute-before
  - component (attribute, binding): duplicate-component-attribute, duplicate-component-binding
  - near misses: duplicate-case-sensitive, duplicate-this-allowed, duplicate-other-directive-allowed
- `bind.early.expression`
  - rejected forms: expression-optional-chain, expression-this, expression-this-member-call, expression-call-object, expression-new, expression-literal, expression-literal-member, expression-object-literal, expression-array, expression-template-literal, expression-assignment, expression-binary
  - await as the whole expression (async on and off): expression-await-whole-async-on, expression-await-whole-async-off; await inside a computed key: see `bind.early.await` (await-in-binding)
  - on a component: expression-on-component
  - accepted forms: expression-identifier, expression-member-chain, expression-parenthesized-identifier, expression-computed-member
- `bind.early.function-arity`: function-binding-getter-only (1), function-binding-three (3), function-binding-three-component; near miss: function-binding-ok
- `bind.early.parens`: function-binding-parens, function-binding-parens-identifiers, function-binding-parens-comment-brace (expected failure, Annex F); near miss: function-binding-paren-in-comment
- `bind.early.unresolved`
  - undeclared identifier: unresolved-identifier; referenced global: unresolved-global-reference; `undefined`: unresolved-undefined; on a component: unresolved-on-component
  - near misses: unresolved-identifier-this, unresolved-member, group-unresolved-member (expected failure, Annex F), plain-let-binding
- `bind.early.assignment`
  - const: constant-binding, derived-const-binding; import: constant-import, constant-import-component; await then/catch value: await-then-binding, await-catch-binding; let: directive (legacy): let-directive-binding
  - each item in runes mode: each-item-binding, each-destructured-this
  - snippet parameter: snippet-parameter-binding
  - near misses: constant-member, each-item-member-binding, each-item-binding-legacy (legacy mode)
- `bind.early.group-function`: group-function-binding, target-component-group-function
- `bind.early.group-snippet`: group-snippet-parameter; near miss: snippet-parameter-member-checked
- `bind.early.await`
  - in the expression: await-in-binding; in the setter body: await-in-setter-body; in the getter body: await-in-getter-body
  - option off: await-in-setter-without-async
  - near miss (nested function): await-in-nested-function
- `bind.accessors.derived`
  - override and reset by dependency: derived-binding; const derived: derived-const-binding
  - derived read through a function binding: select-function-binding-derived

## Binding targets (02-binding-targets)

- `bind.target.unknown-name`: target-unknown-name, target-unknown-name-window, target-name-case-sensitive, target-window-name-case, target-name-with-colon
- `bind.target.valid-elements`
  - one negative per restricted row: value (target-value-on-div, target-value-on-option, target-value-on-custom-element, target-value-on-svelte-element), checked (target-checked-on-textarea), indeterminate (target-indeterminate-on-div), group (target-group-on-select), files (target-files-on-textarea), open (target-open-on-div, target-open-on-dialog, target-open-on-svelte-element), media (target-media-on-div, target-media-on-img), videoWidth (target-videowidth-on-audio, target-videowidth-on-img), natural size (target-natural-on-div, target-natural-on-video), window (target-window-binding-on-div, target-window-binding-on-body), document (target-document-binding-on-div)
  - positives: target-indeterminate, target-window-online
- `bind.target.invalid-elements`: target-content-on-window, target-content-on-document, target-dimension-on-window, target-dimension-on-document, target-resize-on-window
- `bind.target.general`
  - svelte:element: target-general-on-svelte-element, target-content-on-svelte-element
  - svelte:body: target-dimension-on-body
  - MathML and custom elements: target-general-on-math-and-custom
  - focused and this on window and document: target-focused-on-window, target-focused-on-document; runtime: focused-window-document, this-special-elements
- `bind.target.input-type`
  - valueless type: target-boolean-type-value, target-valueless-type-value
  - dynamic type with checked, group, files, focused: target-dynamic-type-checked, target-dynamic-type-group, target-dynamic-type-files, target-dynamic-type-focused; quoted dynamic: target-quoted-dynamic-type-checked
  - allowed: target-dynamic-type-value, target-mixed-type-value, target-dynamic-type-this; runtime with dynamic type: input-type-dynamic-number
- `bind.target.checked-type`: target-checked-no-type, target-checked-radio, target-checked-uppercase-type; positive: target-checked-checkbox
- `bind.target.files-type`: target-files-no-type, target-files-text-type, target-files-uppercase-type; positive: target-files-file
- `bind.target.select-multiple`: target-dynamic-multiple, target-quoted-dynamic-multiple, target-dynamic-multiple-other-binding; allowed: target-static-multiple, target-dynamic-multiple-this, target-multiple-uppercase
- `bind.target.svg-offset-width`: target-offsetwidth-svg, target-offsetwidth-font; allowed: target-offsetheight-svg, target-offsetwidth-svg-a
- `bind.target.contenteditable`: missing (target-contenteditable-missing, target-contenteditable-spread, target-contenteditable-uppercase), dynamic (target-contenteditable-dynamic, target-contenteditable-quoted-dynamic); allowed: target-contenteditable-boolean, target-contenteditable-static-false, target-contenteditable-plaintext, target-content-on-svelte-element
- `bind.target.attribute-names`: target-checked-uppercase-type, target-contenteditable-uppercase, target-multiple-uppercase
- `bind.target.component`: target-component-any-name, target-component-function-binding

## Runtime model (03-binding-runtime)

- `bind.runtime.after-attributes`: after-attributes (spread type), input-type-dynamic-number (attribute and spread type), after-attributes-of-async-step (only the attributes wait for a step of the script; expected failure, Annex F)
- `bind.runtime.spread`
  - setup, both orders, later re-spread: input-spread-precedence (client); server and hydrate: input-spread-precedence-server (expected failure, Annex F)
  - select re-spread keeps selection: select-spread-reapplied
  - re-spread with the same and with another value: spread-same-value-reapplied
  - only the attributes wait for a step of the script: after-attributes-of-async-step (expected failure, Annex F)
- `bind.runtime.after-blockers`
  - element binding: after-top-level-await
  - component, function binding and bind:this: after-top-level-await-function
  - n/a with experimental.async off: there are no script steps
- `bind.runtime.update`: input-value-two-way, input-value-legacy (legacy), non-state-variable, set-untracked
- `bind.runtime.member`: input-value-member (computed key changed after setup: the new property is shown and assigned), input-value-in-each, checked-in-each, value-accessor-clamp (accessor), component-bind-accessor-in-const
- `bind.runtime.function`
  - value: function-binding, value-resync-rejected, value-focused-resync (focused); checked: checked-function-binding; select: select-function-binding-derived
  - component: component-function-binding; bind:this: this-function-binding
- `bind.runtime.function-readonly`: focused (null getter), function-binding-readonly-dimensions
- `bind.runtime.store`
  - element `$store`: store-element-binding (runes), select-store (legacy)
  - element `$store.member`: store-element-binding
  - component: component-store-binding
  - each item of `$store` and prop bound to `$store`: non-reactive-store-indirect
- `bind.runtime.set-untracked`
  - `$effect.tracking()` false in the setter: set-untracked; a select: set-untracked-select
  - bindings that share BindProperty, content and media bindings: set-untracked-open, set-untracked-content, set-untracked-media (expected failures, Annex F)
  - signals read by the setter are not dependencies of the running effect: set-untracked-not-dependency
  - allowed while a block effect runs (where a write by the block expression would be rejected): set-untracked-block-effect
- `bind.readonly.initial`: focused, img-natural-size, video-size, media-readonly-initial, dimensions-element-size
- `bind.readonly.not-written`: readonly-not-written
- `bind.property.bidirectional`: details-open, indeterminate; nullish not written back: details-open-nullish
- `bind.property.readonly`: img-natural-size, video-size
- `bind.runtime.handler-order-delegated`: handler-sees-updated-value, handler-order-with-spread (with spread attribute)
- `bind.runtime.handler-order-direct`: handler-order-non-delegated, handler-order-non-delegated-spread (spread attribute)
- `bind.dev.non-reactive`
  - plain object member warns, state proxy does not: non-reactive-property-warning
  - `$state.raw` warns on elements and components; accessors and Proxy do not: non-reactive-raw-and-accessors
  - computed member, svelte-ignore scope: non-reactive-array-index-ignored; svelte-ignore and function bindings: non-reactive-property-ignored
  - bind:this inside a block: non-reactive-this-element; outside any block: non-reactive-this-outside-block
  - component prop and bind:this: non-reactive-component
  - store subscription: non-reactive-store; store reached indirectly: non-reactive-store-indirect; near misses of step 3 (each item of a plain array, prop passed from `$store` without bind): non-reactive-store-indirect-near-miss
  - re-check after the object is replaced: non-reactive-recheck (warning assertions guarded by the level)
  - legacy mode: non-reactive-legacy; production mode: non-reactive-prod

## Form controls (04-form-bindings)

- `bind.form-reset.canceled`: form-reset-canceled
- `bind.form-reset.pending-flush`: form-reset-after-pending-flush (option value, default value)
- `bind.value.initial`
  - basic: input-value-two-way; nullish: input-value-nullish; 0, empty String, unicode, later null/undefined/number: input-value-boundary
  - each block: input-value-in-each; if, snippet and key block re-creation: input-value-reinserted; legacy: input-value-legacy
- `bind.value.property`: input-value-two-way (no `value` attribute on the client); input whose value property reflects the attribute: `value-property-attribute`
- `bind.value.input-event`: input-value-two-way, input-value-in-each, input-value-reinserted, input-value-legacy, form-bindings-dev (dev), input-value-async-mode (async on)
- `bind.value.number`: input-number-coercion (number, range, empty to null), input-type-dynamic-number (type changed at runtime, spread), value-accessor-clamp, input-default-value-number, hydrate-user-input-number
- `bind.value.number-same`: input-number-no-rewrite
- `bind.value.resync`: function-binding (transformed), value-resync-rejected (rejected), value-accessor-clamp (accessor), value-focused-resync (focused input)
- `bind.value.default-value`: input-default-value, input-default-value-number, textarea-children-initial
- `bind.value.form-reset`: input-default-value, input-default-value-number, form-reset-all
- `bind.value.textarea`: textarea-value, textarea-children-initial, textarea-children-initial-hydrate (expected failure, Annex F)
- `bind.value.checkbox`: checkbox-value-dev-error (static), checkbox-value-dynamic-type-dev-error (type changes later); production mode does not throw, neither in the binding effect nor on an input event: checkbox-value-prod
- `bind.value.focused-deferred`: value-focused-deferred
- `bind.value.focused-programmatic`: value-focused-programmatic (before and after the user typed), value-focused-effect-write ($effect changing the value the binding assigned)
- `bind.value.date-partial`: value-date-partial (null, undefined and empty String not written while the value property is empty; a date is written), with an instance accessor standing in for a partially typed date
- `bind.checked.initial`: checked-two-way, checked-in-each, checked-function-binding; later null and truthy non-boolean: checked-nullish-update
- `bind.checked.nullish`: checked-two-way (setup), checked-nullish-default-checked (undefined and null with `defaultChecked` assign true; non-nullish overrides), checked-nullish-update (after setup: not assigned)
- `bind.checked.change-event`: checked-two-way, checked-in-each, checked-function-binding, form-bindings-dev, input-value-async-mode
- `bind.checked.form-reset`: checked-form-reset, checked-group-form-reset, form-reset-all
- `bind.indeterminate`: indeterminate
- `bind.group.identity`: group-separate-expressions; equal computed keys in different expressions: group-identity-computed-keys
- `bind.group.per-instance`: group-per-instance-checkbox, group-per-instance-radio
- `bind.group.each`: group-each-index, group-each-index-groups, group-nested-each
- `bind.group.radio`: group-radio, group-dynamic-value, group-radio-number-values, group-radio-no-value (no value attribute), group-legacy, form-bindings-dev
- `bind.group.checkbox`: group-checkbox (null), group-checkbox-nullish (undefined), group-checkbox-proxy-push (mutation), group-keyed-each-reorder (keyed moves), group-member-in-if, group-legacy, form-bindings-dev
- `bind.group.order`: group-checkbox, group-order-inserted, group-member-in-if; order after moves without insertion: implementation-defined (Annex E), group-keyed-each-reorder asserts only the set
- `bind.group.value-identity`: group-object-values, group-radio-number-values, group-duplicate-nan; state proxy against its target, both directions: group-proxy-identity
- `bind.group.no-duplicates`: group-duplicate-values, group-duplicate-nan (NaN, 0 and -0)
- `bind.group.member-removal`: group-member-removed, group-member-in-if (removal and re-insertion)
- `bind.group.form-reset`: group-form-reset, checked-group-form-reset, form-reset-all
- `bind.files`: files, files-set
- `bind.files.form-reset`: files-form-reset

## Select (05-select-bindings)

- `bind.select.single`: select-single, select-optgroup, select-in-each, select-implicit-option-value, select-null-placeholder, select-function-binding-derived, select-spread-reapplied
- `bind.select.no-match`: select-single (after mount), select-undefined-after-mount (undefined after mount), select-late-options (no options yet)
- `bind.select.initial-undefined`: select-initial-undefined; option inserted by a block, disabled first option: select-initial-undefined-block-options; contrast after mount: select-undefined-after-mount
- `bind.select.option-text-value`: select-single
- `bind.select.value-identity`: select-object-values, select-implicit-option-value (number), select-null-placeholder (null and objects); state proxy against its target, both directions: select-proxy-identity
- `bind.select.change-event`: select-single, select-change-no-selection (first enabled option), select-change-none-enabled (null: every option disabled, no options), select-in-each, select-optgroup, select-option-added-keeps-choice, select-store, form-bindings-dev
- `bind.select.multiple`: select-multiple, select-multiple-dynamic (mutation, empty array), form-bindings-dev
- `bind.select.multiple-nullish`: select-multiple
- `bind.select.multiple-invalid`: after setup: select-multiple-invalid-value (dev), select-multiple-invalid-prod (prod); at setup: select-multiple-invalid-initial-dev, select-multiple-invalid-initial-prod (server rendering of a non-array value is not specified, so these run in client and hydrate)
- `bind.select.multiple-initial-undefined`: select-multiple-initial-undefined (expected failure, Annex F), select-multiple-initial-undefined-none
- `bind.select.options-change`: `value` attribute: select-option-value-attribute-changed; insertion: select-options-change, select-late-options, select-option-added-keeps-choice, select-option-inserted-selected (the inserted option has `selected`, so the browser would change the selection); removal of the selected option: select-option-removed, select-option-removed-legacy
- `bind.select.default-value`: select-form-reset, select-multiple-form-reset, select-server-default-value
- `bind.select.form-reset`: select-form-reset, select-multiple-form-reset, form-reset-all
- `bind.select.focused-deferred`: select-focused-deferred; changed by other code while focused, before and after a user change: select-focused-programmatic; by a `change` handler in the batch of the binding: select-focused-written-by-handler (expected failure, Annex F)

## Content bindings (06-contenteditable-bindings)

- `bind.content.set`: contenteditable-innerhtml (number value), contenteditable-innertext, contenteditable-textcontent, contenteditable-to-primitive, contenteditable-nullish-update
- `bind.content.nullish`: contenteditable-textcontent-nullish (setup; after hydration the innerHTML value is parsed, since it may contain hydration markers), contenteditable-nullish-update (after setup)
- `bind.content.children-static`: contenteditable-children-static; other static values: implementation-defined (Annex E)
- `bind.content.input-event`: contenteditable-innerhtml, contenteditable-innertext, contenteditable-textcontent

## Media, image, dimensions, other (07 to 09)

Media and dimension tests stub the host (jsdom has no media pipeline and no layout).

- `bind.media.readonly-initial`: media-readonly-initial
- `bind.media.event-table`: media-readonly-events, video-size
- `bind.media.time-ranges`: media-readonly-initial, media-readonly-events, media-buffered-unchanged
- `bind.media.current-time`: media-current-time, media-not-a-number, media-current-time-destroyed (listener removed with the binding), media-current-time-frames (cancelled and new animation frames after `timeupdate`, while paused and playing)
- `bind.media.paused`: media-paused, media-paused-play-rejected
- `bind.media.volume`: media-volume-muted, media-not-a-number
- `bind.media.muted`: media-volume-muted
- `bind.media.playback-rate`: media-playback-rate, media-playback-rate-nullish, media-not-a-number
- `bind.natural-size`: img-natural-size
- `bind.dimensions.element-size`: dimensions-element-size, function-binding-readonly-dimensions
- `bind.dimensions.resize-observer`: dimensions-resize-observer
- `bind.dimensions.unobserve`: dimensions-element-size
- `bind.open`: details-open, details-open-nullish, details-legacy
- `bind.focused`: focused, focused-window-document

## bind:this (10-bind-this)

- `bind.this.element`: this-element-timing, this-svelte-element (tag change), this-plain-variable, this-non-state-variable, this-if-else-same-variable, this-each-member-prop, this-computed-key-nullish, this-special-elements, this-legacy
- `bind.this.timing`: this-element-timing ($effect.pre and $effect), this-legacy (onMount)
- `bind.this.destroy`: this-null-on-destroy, this-function-binding, this-if-else-same-variable, this-non-state-variable (not overwritten); variable of the expression changed in the destroying batch (read with the previous values): this-computed-key-nullish, this-nullish-object-same-batch
- `bind.this.function`: this-function-binding, this-function-each-reorder
- `bind.this.each`: this-each-array, this-each-index-change, this-each-reorder, this-function-each-reorder, this-each-member-prop, this-each-same-place (the variables change but denote the same place, which the program has assigned; expected failure)
- `bind.this.nullish-object`: this-nullish-object (object made nullish in an earlier batch: no throw, nothing assigned, the previous object keeps the element), this-nullish-object-assign (object undefined at the mount: the assignment throws)
- `bind.this.destroy-timing`: this-destroy-timing (client; server and hydrate run too), this-destroy-order (order of the nulls of several directives)
- `bind.this.component`: this-component, component-dynamic-switch, this-svelte-component-falsy, this-component-in-state

## Component bindings (11-component-bindings)

- `bind.component.get`: component-two-way, component-bind-and-spread, component-binding-in-each, component-binding-legacy-parent; a prop that the child assigns and does not declare bindable: component-not-bindable-reads-reassigned
- `bind.component.set`: component-two-way, component-self-binding, shorthand-component, component-bind-and-spread, component-bind-accessor-in-const, component-binding-in-each, component-binding-legacy-parent, ts-erasure-component
- `bind.component.function`: component-function-binding, component-not-bindable-reads-reassigned
- `bind.component.dynamic`: component-dynamic-switch, component-self-binding, this-svelte-component-falsy
- `bind.component.precedence`: component-binding-over-spread (both orders)

## Server and hydration (12-server-and-hydration)

- `bind.server.omitted`: server-omitted-readonly (all "no" rows together), dimensions-element-size, dimensions-resize-observer, files, focused, img-natural-size, indeterminate, media-readonly-initial, function-binding-readonly-dimensions, this-element-timing; on a select with a value: select-server-omitted-bindings (expected failure, Annex F), select-server-omitted-no-value
- `bind.server.value`: input-value-two-way, input-value-server-boundary (empty String, 0, escaping), input-value-boundary (unicode), input-number-coercion, input-value-async-mode
- `bind.server.file-value`: input-file-value-server, input-file-value-server-order (expected failure, Annex F), server-omitted-readonly
- `bind.server.default-value`: input-default-value-server (expected failure, Annex F)
- `bind.server.textarea`: textarea-value, textarea-value-empty-ssr, textarea-value-falsy-ssr, textarea-server-escaping
- `bind.server.select`: select-single, select-multiple, select-multiple-dynamic, select-optgroup, select-in-each, select-implicit-option-value, select-store, select-function-binding-derived, select-server-default-value
- `bind.server.checked`: checked-two-way, input-value-async-mode
- `bind.server.default-checked`: checked-default-checked-server (expected failure, Annex F)
- `bind.server.group`: group-radio, group-checkbox, group-legacy, group-radio-number-values, group-radio-no-value
- `bind.server.group-nullish`: group-server-undefined-checkbox (expected failure, Annex F)
- `bind.server.open`: details-open, details-closed-server, details-open-nullish, details-legacy
- `bind.server.content`: contenteditable-innerhtml, contenteditable-innertext, contenteditable-textcontent, contenteditable-textcontent-nullish, contenteditable-falsy-ssr, contenteditable-server-escaping (output parsed: escapes and attribute serialization not asserted)
- `bind.server.spread`: input-spread-precedence-server (expected failure, Annex F)
- `bind.server.function`: function-binding-server, select-function-binding-derived
- `bind.hydrate.user-input`: hydrate-user-input-preserved (text, checkbox), hydrate-user-input-number (number); value changed by sanitization: `hydrate-sanitized-value`
- `bind.hydrate.group`: hydrate-group-checkbox, hydrate-user-input-preserved (radio), hydrate-user-input-radio-each; unchecked member of a checkbox group: `hydrate-group-checkbox-unchecked` (expected failure, Annex F); radio group without a checked member: `hydrate-group-radio-none-checked`
- `bind.hydrate.textarea-children`: textarea-children-initial-hydrate (expected failure, Annex F)
- `bind.hydrate.files`: files
- `bind.hydrate.remove-defaults`: form-reset-all (through a reset). The time of the removal is implementation-defined (Annex E), so other hydrate tests compare value and checked properties and assert attribute-free markup in client mode only; likewise for `textarea` children and for innerHTML read after hydration (hydration markers are implementation-defined); inputs whose value property reflects the attribute: `hydrate-defaults-reflected-value`

## Modes not applicable

- server mode for client-only behavior (events, effects, media, dimensions, focus): n/a, server rendering never assigns bound values (`bind.server.omitted` and the rows marked "no").
- hydrate mode for the `bind.hydrate.*` tests that simulate user input: client mode is meaningless (the change must happen between server rendering and hydration).
- experimental.async on: only `bind.runtime.after-blockers`, `bind.early.await`, `bind.value.focused-deferred` and `bind.select.focused-deferred` depend on it; input-value-async-mode checks that ordinary bindings are unchanged.
- legacy mode: bindings are the same in both modes except `bind.dev.non-reactive` (runes only, non-reactive-legacy) and `bind.early.assignment` for each items (each-item-binding-legacy); legacy samples: input-value-legacy, group-legacy, details-legacy, this-legacy, select-store, component-binding-legacy-parent, let-directive-binding.
