# Annex B (legacy mode) facet checklist

Requirement id -> facet -> tests (directory names under `tests/suite/91-legacy/` unless prefixed with another area) or `n/a: reason`.

Facets: **basic** (positive case), **boundary** (edge inputs), **negative** (errors, warnings, conditions that must not trigger), **modes** (client / server / hydrate, dev / prod, runes / legacy, `experimental.async`), **interaction** (other constructs), **dynamic** (updates after the initial render, removal, re-insertion), **branches** (one test per observable algorithm step).

Conventions used below:

- A runtime test without a `modes` restriction runs in client, server and hydrate mode; "C/S/H" marks such tests. "C/H" means client and hydrate only.
- Tests that run in hydrate mode with a bound `input` (`bind:value`) never put that input in compared HTML (`html`, `htmlEqual` of a region containing it): the time at which the server-rendered `value` attribute is removed after hydration is implementation-defined (Annex E, bind.hydrate.remove-defaults). They check `input.value` and the surrounding text instead, and keep the server HTML in `ssrHtml`.
- Production mode is the default of every test; the `dev-*` tests repeat the main behaviors of each clause in development mode.
- Compile-time rules (early errors and warnings) are independent of client/server/hydrate and dev/prod: the harness compiles compile-kind tests once with `generate: 'client'`. For them "modes" lists only runes/legacy where the rule depends on the mode.
- `experimental.async` changes the behavior of this annex only for `createClassComponent` and the static `render` of `asClassComponent`; elsewhere it is "n/a: legacy components are not affected by async mode". Client-side tests compiled with `experimental.async` are avoided because async mode is a process-wide flag of the reference runtime that would leak into later tests of the same worker.

## 01-state

### legacy.state.assignment
- basic: state-assignment (C/S/H)
- boundary: state-update-expression (prefix/postfix values), state-logical-assignment (`||=`, `&&=`, `??=`, short-circuit), state-destructuring-assignment (array swap, object rest), state-chained-assignment, state-assignment-during-init (assignments inside initializers and loop heads)
- negative: state-assignment-shadowed-in-handler (a shadowing loop variable of the same name is not affected)
- modes: C/S/H in all of the above; state-assignment-timing (C/H); dev: dev-state-and-reactive
- interaction: state-assignment-in-each-handler (each + if), state-assignment-in-script-function (loop in a script function)
- dynamic: state-assignment, state-assignment-timing (applied at the next flush / tick, not synchronously)
- branches: n/a: LegacyAssign has a single observable step
- boundary (wave 2): state-assignment-shadowed-in-script-function (shadowing loop in a nested function of a script function)

### legacy.state.classification
- basic: state-not-referenced-not-reactive (C)
- boundary: state-classification-handler-reference (referenced only inside a template event handler is still state), state-classification-reactive-reference (referenced only in a reactive statement)
- negative: state-classification-script-only (assigned and read only in script functions called from the template: no update), state-not-referenced-not-reactive
- modes: C/S/H (handler-reference, script-only); C/H (reactive-reference)
- interaction: state-classification-handler-reference (unmarked template call)
- dynamic: all of the above click and flush
- branches: step 3a state-classification-handler-reference; step 3b state-classification-reactive-reference; step 4a state-each-item-invalidates; step 4b state-each-item-transitive; step 5 state-classification-script-only

### legacy.state.const-mutation
- basic: state-const-mutation
- boundary: state-const-mutation-in-function (mutated only inside a script function), reactive-mutate-const-target (const that is the target of a reactive member assignment)
- negative: n/a: a const that is not mutated has nothing to update
- modes: C/S/H
- interaction: state-import-mutation-reactive (with reactive statements)
- dynamic: all of the above

### legacy.state.module-script
- basic: state-module-script-not-reactive (C)
- boundary/negative: the test is itself the negative case (assigning from the template does not update)
- modes: client only: the assertion is about updates after interaction; server renders once
- interaction: reactive-module-dependency (warning when a reactive statement reads such a binding)
- dynamic: state-module-script-not-reactive

### legacy.state.mutation
- basic: state-mutation-root
- boundary: state-mutation-deep (nested members, computed index, `length`), state-mutation-update-expression (`++`, `+=` on members)
- negative: state-mutation-update-expression (other bindings are not invalidated)
- modes: C/S/H; dev: dev-state-and-reactive
- interaction: reactive-mutation-dependency (reactive statements), 14-element-directives/style-legacy-mutation, 14-element-directives/use-legacy-mutation
- dynamic: all of the above
- branches (wave 2): state-mutation-as-expression-value (LegacyMutate step 4: the value of the assignment / update expression is returned, also inside an `if` condition)

### legacy.state.equality
- basic: state-safe-equals (C/H)
- boundary: state-equality-boundaries (`-0` vs `0`, `null`, `undefined`, equal strings, same function), state-object-assign-always (same object)
- negative: state-safe-equals, state-equality-boundaries (no invalidation)
- modes: C/H: the observable is re-runs after interaction; the server has no updates
- dynamic: all of the above
- branches: SafeEquals steps 1-3: NaN (state-safe-equals), primitive (state-equality-boundaries), object/function (state-object-assign-always, state-equality-boundaries)

### legacy.state.method-call
- basic/negative: state-method-call-no-update (C/S/H)
- dynamic: same test

### legacy.state.self-assignment
- basic: state-method-call-no-update (C/S/H)
- interaction: reactive-store-self-assignment (self-assignment of a store subscription)

### legacy.state.import-mutation
- basic: state-import-mutation (C)
- interaction: state-import-mutation-reactive (reactive statement depending on the import; C/S/H)
- dynamic: both

### legacy.state.each-item-assign
- basic: state-each-item-assign
- value of the expression, also of a member assignment (EF): state-each-item-assign-value
- boundary: state-each-item-assign-destructured, state-each-item-destructured-default-bind (default value in the pattern), state-each-item-shadow-bind (context shadows the collection binding)
- modes: C/S/H
- interaction: state-each-item-assign-keyed (keyed each), state-each-item-assign-index (with an index), state-each-item-bind, state-each-item-transitive-bind (`bind:`)
- dynamic: all of the above
- branches: LegacyEachItemAssign step 1 (identifier) state-each-item-assign; step 2 (destructured) state-each-item-assign-destructured; step 3 state-each-item-invalidates
- interaction (wave 2): state-each-item-bind-sibling-each, reactive-each-bind-const-collection (reactive statement depending on the collection)

### legacy.state.each-item
- basic: state-each-item-invalidates
- interaction: state-each-item-shadow-bind, state-each-item-transitive
- modes: C/S/H
- dynamic: all of the above
- interaction (wave 2): state-each-item-bind-sibling-each (bind: on an item updates a sibling each block over the same const collection)

### legacy.state.each-item-transitive
- basic: state-each-item-transitive
- negative: state-each-item-transitive-explicit (a `let` assigned by a reactive statement is not followed)
- interaction: state-each-item-transitive-bind (`bind:`)
- modes: C/S/H

### legacy.state.each-item-enclosing
- basic: state-each-item-nested (C/S/H)

### legacy.state.each-item-class
- basic: state-each-class-collection (expected failure: reference defect, see Annex F)

### legacy.state.mutated-class
- basic: state-mutated-class (expected failure: reference defect, see Annex F)

### legacy.state.select-indirect
- basic: state-select-indirect (C/H)
- negative: state-select-indirect-near-miss (assigning the bound binding itself, or no `bind:value`)

### legacy.template.coarse
- basic: marked-template-call-coarse
- boundary: marked-template-member-coarse (function binding that is not reassigned is not a dependency)
- interaction: marked-template-prop-deep (props read recursively), template-binding-nested-state (state proxies in a prop, a const tag, a then binding and a let: binding); n/a: state proxies in each contexts and snippet parameters (impl-defined, Annex E)
- modes: C/S/H, C/H
- dynamic: all
- boundary (wave 3): the `this` expression of svelte:component and svelte:element, whether state read only inside a called function is a dependency: n/a, implementation-defined (Annex E; the reference tracks it as in runes mode, Svelte 4 did not)
- exception, MUST half (wave 4): svelte-component-expression-coarse (svelte:component: re-evaluated on a static dependency change, not on unrelated state; C/S/H), svelte-element-this-coarse (svelte:element: the same; C/S/H)

### legacy.template.unmarked
- basic: unmarked-template-call-fine
- interaction: state-classification-handler-reference
- modes: C/S/H

### legacy.immutable.equality
- basic: immutable-option (C/H), immutable-svelte-options (C/H)
- boundary: immutable-each-mutation (mutation of an array element), immutable-implicit-reactive (implicitly declared reactive binding)
- negative: immutable-svelte-options-false (the attribute `false` overrides the option)
- modes: C/H: observable only through updates; legacy only (runes components behave as immutable: n/a)
- dynamic (wave 2): immutable-mutation-then-reassign (mutation ignored, a later reassignment shows the mutated value)

### legacy.immutable.svelte-options
- basic: immutable-svelte-options
- boundary: immutable-svelte-options-false (attribute takes precedence over the compile option)

### legacy.immutable.props
- basic: immutable-props (C)
- interaction: lifecycle-immutable-props

### legacy.immutable.deprecated
- basic: immutable-deprecated-runes (compile-warning)
- negative: immutable-svelte-options-false (legacy mode: the attribute is not warned about there; the runtime test lists only the warning of the compile option, which belongs to `options.compile.deprecated-warning` in 01-source-text)

## 02-reactive-statements

### legacy.reactive.runes-invalid
- basic: reactive-nested-label-runes (C)
- negative: the runes-mode error for top-level `$:` is `mode.runes.reactive-statement` (01-source-text)

### legacy.reactive.cycle
- negative: reactive-cycle (two statements), reactive-cycle-three, reactive-cycle-destructuring, reactive-cycle-update-expression
- boundary (must not trigger): reactive-cycle-self-ok (self-dependency), reactive-no-cycle-separate-bindings (diamond)
- modes: n/a: compile-time rule of legacy mode only

### legacy.reactive.invalid-placement
- basic: reactive-invalid-placement (function and block), reactive-invalid-placement-if-block, reactive-module-script-placement, reactive-invalid-placement-template
- interaction: reactive-invalid-placement-runs-once (runtime: runs when reached, not reactively)

### legacy.reactive.module-dependency
- basic: reactive-module-dependency
- boundary: reactive-module-dependency-update (reassigned with `++`, two references)
- negative: reactive-module-dependency-not-reassigned

### legacy.reactive.implicit-declaration
- basic: reactive-topological
- boundary: reactive-implicit-destructuring (object), reactive-implicit-array-destructuring (holes, defaults, rest), reactive-implicit-store-destructured (undefined parts), reactive-implicit-self-dependency
- negative: reactive-implicit-member-not-declared (member target), reactive-implicit-not-if-declared (assignment inside `if`), reactive-implicit-store-assignment (`$store` is not declared), reactive-block-local-not-implicit
- modes: C/S/H
- interaction (wave 2): reactive-implicit-read-by-handler (read by a script function called from an event handler, before and after an update)

### legacy.reactive.dependencies
- basic: reactive-indirect-dependency
- boundary: reactive-compound-assignment-dependency, reactive-update-expression-dependency, reactive-subscript-assignment-target, reactive-mutate-const-target
- negative: reactive-assignment-target-not-dependency, reactive-computed-key-not-dependency, reactive-function-not-tracked, reactive-no-dependencies
- interaction: state-import-mutation-reactive (import dependency)
- modes: C/S/H, C/H
- interaction (wave 2): reactive-each-bind-const-collection (const collection invalidated through bind: on an item)

### legacy.reactive.store
- basic: reactive-store-dependency
- boundary: reactive-store-self-assignment, reactive-implicit-store-destructured
- modes: reactive-server-store (server)

### legacy.reactive.props
- basic: props-reactive-statement
- interaction: reactive-prop-overwritten (accessor overrides the prop assigned by a statement)
- interaction (wave 2): reactive-store-set-in-statement

### legacy.reactive.dollar-props
- basic: reactive-dollar-props (C), reactive-dollar-props-hydrate (C/S/H, also `$$restProps`)
- negative: dollar-props-reactive-per-instance (changes of another instance's props do not re-run)
- interaction (wave 2): rest-props-reactive-and-spread (`$$restProps` with keys added by a spread)

### legacy.reactive.topological
- basic: reactive-topological
- boundary: reactive-declaration-order-independent, reactive-order-by-name, reactive-no-cycle-separate-bindings (diamond)
- interaction: reactive-mutual-via-function (assignment inside a called function does not order)
- modes: dev: dev-state-and-reactive
- boundary (wave 2): reactive-block-assigns-several (block statement assigning several bindings, written after its dependant)

### legacy.reactive.initial-run
- basic: reactive-initial-order
- boundary: reactive-no-dependencies, reactive-after-script-statements (functions called by the script see implicit bindings undefined), reactive-declaration-order-independent
- modes: reactive-timing-hydrate (C/H; DOM present when hydrating)

### legacy.reactive.rerun
- basic: reactive-mutation-dependency, reactive-topological
- modes: dev: dev-state-and-reactive

### legacy.reactive.timing
- basic: reactive-before-dom (C)
- modes: reactive-timing-hydrate (C/H)

### legacy.reactive.once-per-flush
- basic: reactive-batched
- boundary: reactive-rerun-same-flush (re-run when a later effect changes a dependency)
- interaction: reactive-mutual-via-function
- interaction (wave 2): lifecycle-reactive-loop-guard-in-each (20 instances with beforeUpdate)

### legacy.reactive.self-invalidation
- basic: reactive-self-invalidation
- boundary: reactive-implicit-self-dependency

### legacy.reactive.statement-kinds
- basic: reactive-block-and-if
- boundary: reactive-for-and-switch, reactive-block-local-declarations
- interaction (wave 2): reactive-block-assigns-several

### legacy.reactive.break
- basic: reactive-break (C/S/H)
- boundary: reactive-break-in-nested-loop (`break` of an inner loop is ordinary)

### legacy.reactive.writes
- basic: reactive-write-in-derived-allowed
- interaction (wave 2): reactive-store-set-in-statement (stores set by a child statement, one of them read by the parent for the prop)

### legacy.reactive.server
- basic: reactive-server
- boundary: reactive-server-store, reactive-after-script-statements (server mode)

## 03-props

### legacy.props.declare
- basic: props-export-let
- boundary: props-unicode-name, props-export-var
- modes: C/S/H
- boundary (wave 2): props-multiple-declarators (`export let a, b = 1, c`)

### legacy.props.specifier
- basic: props-export-alias
- boundary: props-specifier-keyword-name (`class`), props-export-var (`var` specifier)
- dynamic: props-specifier-keyword-name

### legacy.props.destructuring
- basic: props-destructured-export (object + nested array)
- boundary: props-destructured-array-rest (array rest element)

### legacy.props.specifier-class
- basic: props-export-class-specifier (expected failure: reference defect, Annex F)

### legacy.props.exports
- basic: props-export-const-function, props-mount-exports (C)
- negative: props-exports-not-props-runtime (values passed under export names are ignored)
- boundary: props-export-class-specifier

### legacy.props.exports-bind / legacy.props.exports-bind.destroy
- basic: props-exports-bind (C/H)
- dynamic: props-exports-bind-destroy (C/H)
- modes: server n/a: bindings to exports are client behavior

### legacy.props.runes-invalid
- basic: export-specifier-let-runes (compile)
- dynamic: export-specifier-let-runes-runtime (C/H: the specifier is an export of the instance, not a prop)

### legacy.props.unused
- basic: export-let-unused (one warning per prop, including `export var` and specifiers)
- negative: export-let-used-store, export-let-used-in-template-only, export-let-used-as-component, export-let-unused-specifier-function (functions and classes not warned)
- negative (wave 2, also cite markup.ignore.script): export-let-unused-svelte-ignore (svelte-ignore suppresses the warning of the next declaration only), export-let-unused-svelte-ignore-other-used (pair: the declaration not preceded by the comment is used, no warning; fails if the comment applies to the wrong declaration)

### legacy.props.default
- basic: props-export-let
- boundary: props-default-null (null, 0, empty string, explicit undefined), props-default-uses-other-prop
- boundary (wave 2): props-multiple-declarators

### legacy.props.default-lazy
- basic: props-default-lazy

### legacy.props.default-not-restored
- basic: props-default-undefined-later
- the value was never read by the child: props-default-not-restored-unread (expected failure of the reference); near miss, a value replaced before the flush: props-default-kept-undelivered

### legacy.props.update
- basic: props-export-let, props-reactive-statement
- modes: dev: dev-props-and-bind

### legacy.props.equality
- basic: props-same-primitive (C)
- boundary: props-nan-equality (C/H; NaN and equal strings)

### legacy.props.object-change
- basic: props-mutable-child-sees-mutation (C)
- interaction: marked-template-prop-deep, slot-let-parent-mutation

### legacy.props.local-assignment
- basic: props-local-override
- interaction: reactive-prop-overwritten

### legacy.props.bind
- basic: props-bind
- boundary: props-bind-member-expression (member and each item targets)
- interaction: props-bind-in-reactive-parent, svelte-component-bind-recreated
- modes: dev: dev-props-and-bind

### legacy.props.bind-default
- basic: props-bind, props-bind-member-expression

### legacy.props.mutation
- basic: props-mutation-parent

### legacy.props.mutation-unbound
- basic: props-mutation-unbound (C/S/H)
- boundary: props-mutation-unbound (nested property `obj.a.n`, repeated mutation)
- negative: props-mutation-unbound (the parent's `{o.a.n}` is not updated)
- dynamic: props-mutation-unbound (the prop takes the next object the parent passes)

### legacy.props.each-item
- basic: props-each-item-mutation (item mutation, ported from runtime-legacy/event-handler-each-context-invalidation)
- branches: LegacyEachItemAssign step 1 (identifier context) props-each-item-assign; mutation of an item props-each-item-mutation
- dynamic: props-each-item-mutation (two successive toggles)

### legacy.props.bind-runes-child-mutation
- basic: props-bind-runes-child-mutation
- negative: props-bind-runes-child-mutation-near-miss

### legacy.props.dollar-props
- basic: dollar-props
- boundary: dollar-props-spread-dynamic-keys (keys added by a later spread), dollar-props-reserved (no slot/event/children keys)
- interaction: dollar-props-slot-prop (passed as a slot prop), dollar-props-reactive-per-instance
- interaction (wave 2): dollar-props-spread-to-child (spread onto a child, overridden by a later attribute; dynamic), slot-fallback-dollar-props (in slot fallback content)
- boundary (wave 3): dollar-props-key-order (keys in the order of the props object, spread in the middle)

### legacy.props.rest-props
- basic: rest-props
- boundary: rest-props-excludes-exports (exported names and specifier names), dollar-props-reserved
- interaction: rest-props-spread-element (spread onto an element)
- dynamic: dollar-props-spread-dynamic-keys, rest-props-spread-element
- boundary/dynamic (wave 2): rest-props-reactive-and-spread (function export excluded, spread keys added later, values in reactive statements; the order of Object.values follows the key order now stated in sec-legacy-dollar-props)
- boundary (wave 3): dollar-props-key-order (key order of the props object, declared prop left out)

### legacy.props.dollar-props-write
- basic: dollar-props-write, rest-props-write
- interaction: dollar-props-reactive-write (from a reactive statement)
- dynamic: rest-props-override-delete (override replaced by the parent's next value)

### legacy.props.rest-props-delete
- basic: rest-props-override-delete

### legacy.accessors.option
- basic: accessors-option (C)
- modes: accessors-hydrate (C/H)
- boundary: accessors-hydrate (prop without default), component-api-4-accessors-forced
- server: n/a: accessors are properties of the client instance

### legacy.accessors.svelte-options
- basic: accessors-svelte-options (C)
- negative: accessors-svelte-options-false (`accessors={false}` overrides the option)

### legacy.accessors.runes
- negative: accessors-runes-ignored (C)

### legacy.accessors.deprecated
- basic: accessors-deprecated-runes (compile-warning)

## 04-events

### legacy.on.syntax
- basic: on-syntax-whitespace
- boundary: on-name-with-colon, on-quoted-expression
- interaction: on-svelte-element-listener (svelte:element), svelte-component-once-modifier, svelte-self-events-and-slots
- boundary (wave 2): on-hyphenated-event-names (hyphens in event types of elements, components and forwarding directives)

### legacy.on.early.missing-name
- negative: on-early-missing-name, on-early-missing-name-modifier, on-early-missing-name-value

### legacy.on.early.value
- negative: on-early-text-value (quoted text), on-early-unquoted-text-value, on-early-empty-quoted-value, on-early-mixed-quoted-value, on-early-two-expression-tags
- boundary (must not trigger): on-quoted-expression

### legacy.on.early.modifier
- negative: on-early-invalid-modifier, on-early-invalid-modifier-svelte-element, on-early-modifier-case-sensitive, on-early-empty-modifier
- boundary (must not trigger): on-all-modifiers-ok, on-window-modifiers-unchecked

### legacy.on.early.passive
- negative: on-early-passive-nonpassive, on-early-passive-prevent-default, on-early-passive-reversed, on-early-prevent-default-passive (svelte:element)
- boundary (must not trigger): on-all-modifiers-ok

### legacy.on.early.component-modifier
- negative: on-early-component-modifier, on-early-component-modifier-once-twice, on-early-component-modifier-svelte-component, on-early-component-modifier-svelte-self
- boundary (must not trigger): on-component-once, svelte-component-once-modifier

### legacy.on.deprecated
- basic: on-runes-element-deprecated, on-deprecated-svelte-element
- negative: on-deprecated-not-window, on-legacy-no-warning

### legacy.on.runes-mode
- basic: on-runes-element-deprecated, on-component-runes-parent

### legacy.on.element
- basic: on-element-listener
- boundary: on-null-handler, on-handler-return-ignored (return value ignored)
- arguments (wave 4): on-handler-arguments (the handler, a function value or an inline function expression, receives exactly one argument, the event)
- negative/branches (wave 3): on-handler-not-callable (step 2: a non-callable, non-nullish value throws a TypeError at dispatch, reported; the next listener still runs; C/H)
- interaction: on-element-in-each (keyed each, items added), on-svelte-element-listener (re-created element)
- modes: dev: dev-events-and-dispatcher
- dynamic (wave 2): on-element-removed-listener (re-created element; the blur-on-removal facet of runtime-legacy/event-handler-removal is n/a: whether the host fires blur when a focused element is removed is host-dependent, jsdom does not), on-keyed-each-reorder-modifier (keyed each by id, items with changing labels; clicked after filling, in reversed order and after restoring)
- negative: whether a removed non-media element keeps its listener is implementation-defined (Annex E); see legacy.on.teardown-media

### legacy.on.binding-order
- basic: on-bind-order
- boundary: on-bind-order-checked, on-bind-order-use (with an action)

### legacy.on.multiple
- basic: on-multiple-same-event
- boundary: on-modifier-capture-same-element (capture listeners of the target first)
- interaction: dev-events-and-dispatcher (two forwarding directives)

### legacy.on.handler-dynamic
- basic: on-handler-reassigned
- boundary: on-null-handler
- interaction: on-component-handler-dynamic (on a component)
- interaction (wave 2): on-modifier-once-handler-reassigned (with once)
- dynamic (wave 3): on-handler-not-callable (null -> 42 -> undefined)

### legacy.on.special-elements
- basic: on-window (C), on-special-elements-document-body
- dynamic: on-special-elements-removed (removed on destroy, re-added on re-creation; C/H)
- interaction: on-body-once (modifier)

### legacy.on.modifier.* (one test per modifier)
- prevent-default: on-modifier-prevent-default; interaction on-forward-with-modifier, on-keyed-each-reorder-modifier (wave 2)
- stop-propagation: on-modifier-stop-propagation
- stop-immediate-propagation: on-modifier-stop-immediate
- capture: on-modifier-capture; boundary on-modifier-capture-order; interaction on-media-element-teardown-modifiers (capture listener of a video runs before the listener of its source child)
- once: on-modifier-once, on-modifier-once-prevent-default; interaction on-body-once, on-media-element-teardown-modifiers; dynamic (wave 2) on-modifier-once-handler-reassigned; boundary (wave 3) on-modifier-once-per-instance (once state per listener: two component instances, two each iterations)
- passive: on-modifier-passive; boundary on-modifier-passive-prevent-ignored
- nonpassive: on-modifier-nonpassive (C/H)
- self: on-modifier-self; boundary on-modifier-self-skips-prevent-default; interaction (wave 2) on-modifier-self-dynamic-handler (reassigned handler binding)
- trusted: on-modifier-trusted (negative: script-dispatched event); on-modifier-trusted-positive (positive: host-fired change of a checkbox, isTrusted true)
- order: on-modifier-order, on-modifier-once-prevent-default, on-modifier-self-skips-prevent-default (OnDirectiveHandler steps 4-9)
- duplicate: on-duplicate-modifier (C)

### legacy.on.teardown-media
- basic: on-media-element-teardown (C/S/H; the listener of a removed `video` is not called)
- boundary: on-media-element-teardown-audio (`audio`; re-created element gets its own listener)
- interaction: on-media-element-teardown-unmount (destroyed by `unmount` of the component, C/H), on-media-element-teardown-forward (forwarding `on:play`), on-media-element-teardown-modifiers (once, capture, preventDefault|stopPropagation; each checked before the teardown), on-media-element-teardown-svelte-element (`svelte:element this="video"`)
- negative: other elements: n/a, implementation-defined (Annex E)

### legacy.on.component
- basic: dispatcher-basic
- negative: on-component-dom-event-not-implicit
- boundary: on-component-null-handler (null and undefined handlers)
- interaction: on-component-in-each, on-svelte-component-events (svelte:component across switches)
- interaction (wave 2): dispatcher-runes-child (runes-mode child), on-hyphenated-event-names, dispatcher-reads-current-state (listener on a component that forwards an element event)

### legacy.on.component-once
- basic: on-component-once
- boundary: on-forward-component-once (forwarding directive)
- boundary (wave 3): on-component-once-per-instance (once state per listener: instances of one directive in an each block, two static instances)
- interaction: on-component-handler-dynamic, svelte-component-once-modifier

### legacy.on.forward
- basic: on-forward-element
- negative: on-forward-no-listener
- boundary: on-forward-this-value (this is the element), on-forward-with-modifier
- interaction: on-forward-from-slot-fallback
- boundary (wave 2): on-hyphenated-event-names
- interaction (wave 2): dispatcher-reads-current-state (element forwarding inside a child whose parent listens with a component listener)
- arguments (wave 4): on-handler-arguments (the listener receives exactly one argument, the DOM event)
- branches (wave 3): dispatcher-listeners-copied (DispatchComponentEvent step 2: a listener added with $on during the dispatch is not called for it)

### legacy.on.forward-component
- basic: on-forward-component
- boundary: on-forward-this-value (this is the exports of the dispatching component)
- interaction: svelte-self-events-and-slots
- interaction (wave 2): on-forward-svelte-component (svelte:component)

### legacy.on.mount-events
- basic: mount-events-option (mount, C)
- modes: mount-events-hydrate (hydrate)

### legacy.dispatcher.dispatch
- basic: dispatcher-basic
- boundary: dispatcher-detail-and-options (no detail gives null)
- negative: dispatcher-listener-throws (exception propagates, later listeners not called)
- modes: dev: dev-events-and-dispatcher
- dynamic (wave 2): dispatcher-reads-current-state (detail built from the current prop value)
- interaction (wave 2): dispatcher-runes-child (runes-mode child), dispatcher-redispatch-detail (re-dispatch from a listener)
- branches (wave 3): dispatcher-listeners-copied (step 3e iterates a copy: a listener added with $on during the dispatch is called only from the next dispatch; C/H, the scenario runs in onMount)
- arguments (wave 4): on-handler-arguments (the listener receives exactly one argument, the CustomEvent)

### legacy.dispatcher.result
- basic: dispatcher-cancelable
- boundary: dispatcher-cancelable-no-prevent, dispatcher-null-options-no-listener, on-component-null-handler

### legacy.dispatcher.options
- basic: dispatcher-detail-and-options (bubbles, non-object options)
- negative: dispatcher-null-options (TypeError), dispatcher-null-options-no-listener (not read without listeners), event-type-object-prototype (EF)

### legacy.dispatcher.outside
- negative: dispatcher-outside-component (C)

### legacy.dispatcher.server
- basic: dispatcher-server (ssr)
- boundary: dispatcher-server-outside-component (no component context; throws on the client)

## 05-slots

### legacy.slot.shadowroot
- basic: slot-element-in-shadowroot (ssr)
- client/server/hydrate (wave 4): slot-element-in-shadowroot-with-content (the parent passes content for the slot name; the slot inside the template stays empty while a slot element of the same name outside it renders the content, also after an update)

### legacy.slot.early.name
- negative: slot-early-name-dynamic, slot-early-name-no-value, slot-early-name-quoted-expression
- boundary (must not trigger): slot-name-near-miss

### legacy.slot.early.name-default
- negative: slot-early-name-default
- boundary: slot-name-near-miss (`Default`)

### legacy.slot.early.attribute
- negative: slot-early-bind, slot-early-directive, slot-early-on-directive, slot-early-use-directive
- boundary (must not trigger): slot-attributes-ok

### legacy.slot.early.snippet-conflict
- negative: slot-snippet-conflict, slot-snippet-conflict-slots-object, slot-snippet-conflict-custom-element
- boundary: slot-snippet-no-conflict

### legacy.slot.deprecated
- basic: slot-deprecated-runes
- negative: slot-no-deprecation-custom-element

### legacy.slot.runes-mode
- basic: slot-runes-works

### legacy.slot.default
- basic: slot-default
- interaction: slot-chained-default, slot-in-if-block, slot-in-svelte-element, slot-in-svg (namespace)

### legacy.slot.named
- basic: slot-named
- boundary: slot-name-with-hyphen (hyphen, non-ASCII)
- interaction: slot-named-fallback-partial, svelte-component-slot-and-spread
- modes: dev: dev-slots-and-dynamic
- boundary (wave 2): slot-names-special-characters (leading digit, hyphen, underscore, character reference, space)
- interaction (wave 2): slot-named-in-if-of-child (slot element inside an if block of the child)

### legacy.slot.fallback
- basic: slot-fallback (white space and comments are no content)
- boundary: slot-named-fallback-partial, slot-comment-removed
- dynamic: slot-fallback-reactive (fallback bound to the child's state)
- interaction: on-forward-from-slot-fallback
- interaction (wave 2): slot-fallback-dollar-props (fallback in a slot forwarded as default content, reads `$$props`), slot-fallback-with-slot-props (content vs fallback per instance, independent updates)

### legacy.slot.multiple
- basic: slot-named-twice, slot-in-each
- dynamic: fragment-multiple-nodes-let
- dynamic (wave 2): slot-fallback-with-slot-props

### legacy.slot.content-scope
- basic: slot-default
- dynamic: slot-in-if-block (re-created with current parent state), slot-chained-default
- dynamic (wave 2): slot-if-before-static-content (if block before static content), slot-key-block-in-default (key block re-creates content; C/S/H), slot-named-in-if-of-child

### legacy.slot.props
- basic: slot-in-each
- boundary: slot-props-name-excluded, slot-props-slot-excluded, slot-props-spread, slot-props-spread-precedence (spread attributes win over attributes and earlier spread attributes)
- interaction: slot-forward-with-let
- boundary (wave 2): slot-props-function-through-nested-slots (function slot prop closing over an enclosing slot prop)

### legacy.slot.props-reactive
- basic: slot-props-reactive
- interaction: slot-let-in-nested-component, slot-let-parent-mutation, dollar-props-slot-prop
- boundary: let-slot-prop-mutated-in-place (same object, legacy and immutable parents; a runes-mode parent is implementation-defined)
- modes: dev: dev-slots-and-dynamic
- interaction (wave 2): let-rename-in-if-nested-component, slot-fallback-with-slot-props, slot-props-function-through-nested-slots

### legacy.slot.server
- basic: slot-ssr; every slot runtime test without a mode restriction also runs in server mode

### legacy.slot.forward
- basic: slot-forward
- boundary: slot-forward-with-let (slot props through forwarding, fallback)

### legacy.slot.comments
- basic: slot-comment-preserved
- negative: slot-comment-removed

### legacy.slot.attribute / legacy.slot-attr.rendered / legacy.slot.attribute-component
- basic: slot-named, slot-attr-default-explicit
- boundary: slot-name-with-hyphen
- attribute-component: let-on-component-with-slot, slot-attribute-component-prop (`slot` passed as a prop)

### legacy.slot-attr.slot-element
- boundary: slot-forward-not-validated

### legacy.slot-attr.early.static
- negative: slot-attr-early-dynamic (element), fragment-slot-dynamic (svelte:fragment), slot-attr-early-component-dynamic (component)
- negative (wave 4): slot-attr-early-no-value (attribute without a value), slot-attr-early-snippet-dynamic (parent is a snippet block), slot-attr-early-svelte-component-dynamic (parent is svelte:component), slot-attr-early-svelte-self-dynamic (parent is svelte:self)
- boundary (wave 4, must not trigger): slot-attr-snippet (text value under a snippet block), slot-attr-custom-element-in-component-dynamic (expression value whose parent is a custom element inside a component element)
- boundary (wave 2, must not trigger): slot-attr-component-dynamic-not-direct-child (dynamic value on a component that is not a direct child of a component)

### legacy.slot-attr.early.placement
- negative: slot-attr-early-placement, slot-attr-early-placement-if-block, slot-attr-early-placement-each-block, slot-attr-early-placement-root, slot-attr-early-nested-in-slotted
- boundary (must not trigger): slot-attr-component-anywhere, slot-attr-custom-element, slot-attr-snippet, slot-attr-svelte-element-owner, slot-attr-duplicate-custom-element-ok
- negative (wave 2): slot-attr-early-placement-component-in-custom-element (component inside a custom element is the owner)
- boundary (wave 2): slot-attr-component-dynamic-not-direct-child
- boundary (wave 4, must not trigger): slot-attr-custom-element-in-component-static, slot-attr-custom-element-in-component-dynamic (the custom element is the nearest owner although a component encloses it; text and expression values; the expression value updates), slot-attr-is-custom-element (a regular element with an `is` attribute is a custom element owner)
- negative (wave 4): slot-attr-early-placement-is-absent (near miss: the same markup without `is`)

### legacy.slot-attr.early.duplicate
- negative: slot-attr-early-duplicate, slot-attr-early-duplicate-fragment, slot-attr-early-duplicate-components, slot-attr-early-duplicate-element-component
- boundary (must not trigger): slot-attr-duplicate-different-components, slot-attr-duplicate-custom-element-ok

### legacy.slot-attr.early.default-duplicate
- negative: slot-attr-early-default-duplicate, slot-attr-early-default-duplicate-component, slot-attr-early-default-duplicate-fragment, slot-attr-early-default-duplicate-comment (preserved), slot-attr-early-default-duplicate-comment-unpreserved
- boundary (must not trigger): slot-attr-default-explicit, slot-attr-default-with-named

### legacy.fragment.slot
- basic: fragment-slot
- interaction: fragment-in-svelte-component, fragment-multiple-nodes-let (each block, let:), slot-named-fallback-partial
- interaction (wave 2): slot-props-function-through-nested-slots (svelte:fragment with let: that renders a slot element)

### legacy.fragment.default
- basic: fragment-default

### legacy.fragment.early.placement
- negative: fragment-early-placement, fragment-early-placement-each-block, fragment-early-placement-nested, fragment-early-placement-self
- boundary: fragment-in-svelte-component

### legacy.fragment.early.attribute
- negative: fragment-early-attribute, fragment-early-on-directive
- boundary: fragment-other-attribute-ignored

### legacy.let.syntax
- basic: let-syntax
- boundary: let-value-patterns

### legacy.let.early.missing-name / value / placement, snippet.props.let-conflict
- negative: let-early-missing-name, let-early-text-value, let-early-placement, let-early-snippet-conflict (the other cases are in 10-template-tags)

### legacy.let.constant
- negative: let-assignment-error, let-update-expression-error
- negative (wave 2): let-bind-constant-error (`bind:` to a renamed let: binding of a named-slot svelte:fragment, `constant_binding`; the plain form is 11-bindings/let-directive-binding and 03-scoping/bind-let-directive)
- negative, must not trigger (wave 3): let-bind-member-computed-key (`bind:value={letters[index]}` with a let: binding as computed key compiles and writes the parent array; C/S/H, inputs kept out of the compared HTML)

### legacy.let.default
- basic: let-syntax
- boundary: slot-let-missing-prop (missing slot prop is undefined)
- interaction: slot-let-in-nested-component, svelte-self-events-and-slots, slot-in-each
- boundary (wave 2): let-scope-default-vs-named (not in scope in named slots; `typeof` of the name is undefined there)

### legacy.let.rename
- basic: let-syntax, slot-in-each
- interaction/dynamic (wave 2): let-rename-in-if-nested-component (in an if block and in the slot of a nested component)

### legacy.let.destructure
- basic: let-destructure
- boundary: let-destructure-nested; let-destructure-default and let-destructure-rest (expected failures: reference defect, Annex F)

### legacy.let.named-slot
- basic: slot-props-name-excluded
- boundary: let-scope-fragment-only (shadowing only inside the fragment)
- interaction: slot-forward-with-let, fragment-multiple-nodes-let
- boundary (wave 2): let-scope-default-vs-named (a named slot without let: sees the parent binding of the same name)

### legacy.let.slotted-component
- basic: let-on-component-with-slot

### legacy.let.children-invalid
- basic: slot-invalid-default-snippet (C; let: on the component element)
- basic (wave 3): slot-invalid-default-snippet-fragment (C/S; let: on a svelte:fragment of the default slot)
- negative (wave 3): fragment-default-children-snippet (a svelte:fragment without let: still gives a usable children snippet; C/S/H, dynamic)
- modes: server: slot-invalid-default-snippet-fragment; hydrate n/a for the throwing case (the server render already throws, so there is nothing to hydrate)

### legacy.let.runes-mode
- basic: let-runes-mode

### legacy.slots-object / legacy.slots-object.runes
- basic: slots-object, slots-object-runes
- boundary: slots-object-named-kinds (svelte:fragment, component, element; absent slots), slots-object-not-reactive (if block content)

### legacy.slot.interop-snippet / legacy.slot.interop-children
- basic: slot-interop-snippet, slot-interop-children
- negative: slot-interop-snippet-prop (snippet as an attribute does not fill a slot), slot-interop-snippet-children-name (a children snippet does not fill a slot named children)
- interaction: slot-interop-snippet-and-content (the content wins over a snippet block of the same slot name)

## 06-dynamic-components

### legacy.svelte-component.static-elements
- basic: legacy-component-static

### legacy.svelte-component.early.*
- missing-this: svelte-component-early-missing-this
- invalid-this: svelte-component-early-bare-this, svelte-component-early-text-this, svelte-component-early-two-chunks; boundary svelte-component-quoted-this
- directive: svelte-component-early-directive, svelte-component-early-use-directive, on-early-component-modifier-svelte-component; boundary svelte-component-once-modifier

### legacy.svelte-component.deprecated
- basic: svelte-component-deprecated
- modes: svelte-component-runes (still works in runes mode)

### legacy.svelte-component.render
- basic: svelte-component-switch
- boundary: svelte-component-quoted-this
- interaction: svelte-component-slot-and-spread (spread, named and default slots)
- dynamic: svelte-component-props-update (prop updates without re-creation)
- interaction (wave 2): svelte-component-bind-this (bind:this; C/S/H, the server leaves the ref unset), svelte-component-expression-coarse (call in the component expression of a marked component, re-evaluated on a static dependency change)

### legacy.svelte-component.switch
- basic: svelte-component-switch
- negative: svelte-component-same-value (same component, no re-creation)
- interaction: svelte-component-bind-recreated (bind:), on-svelte-component-events (on:), svelte-component-outro (transitions, C/H)
- modes: svelte-component-runes; dev: dev-slots-and-dynamic
- interaction (wave 2): svelte-component-bind-this, svelte-component-spread-switch (spread props from a reactive statement)

### legacy.svelte-component.falsy
- basic: svelte-component-switch
- boundary: svelte-component-falsy-values (false, 0, '', null, undefined), svelte-component-ssr-null
- interaction/dynamic: svelte-component-null-in-if
- dynamic (wave 2): svelte-component-expression-coarse (null, then a component)

### legacy.svelte-self.early.placement
- negative: svelte-self-early-root, svelte-self-early-element, svelte-self-early-key, svelte-self-early-await, svelte-self-early-boundary
- boundary (must not trigger): svelte-self-each, svelte-self-in-component, svelte-self-snippet, svelte-self-else-branch

### legacy.svelte-self.deprecated
- basic: svelte-self-deprecated

### legacy.svelte-self.render
- basic: svelte-self-recursion
- interaction: svelte-self-each, svelte-self-else-branch, svelte-self-events-and-slots
- dynamic (wave 2): svelte-self-dynamic-depth (recursion grows and shrinks with props)

## 07-lifecycle

### legacy.lifecycle.before-update / after-update / order
- basic: lifecycle-order (C), lifecycle-before-update-sync (C)
- boundary: lifecycle-multiple-callbacks (several callbacks in registration order)
- modes: lifecycle-hydrate-dom (hydrate), lifecycle-multiple-callbacks (C/H); server: lifecycle-server; dev: dev-lifecycle
- interaction/dynamic (wave 2): lifecycle-before-update-in-each-child (children in an each block, items added), lifecycle-recreated-in-if (destroyed and re-created instance)
- basic (wave 2): lifecycle-after-update-sees-dom (sees the created and the updated DOM; C/S/H, the server leaves the second paragraph empty); dynamic: lifecycle-recreated-in-if

### legacy.lifecycle.reactive-before
- basic: lifecycle-nesting-order; dev-lifecycle
- interaction (wave 2): lifecycle-reactive-loop-guard-in-each

### legacy.lifecycle.nesting
- basic: lifecycle-nesting-order
- boundary: lifecycle-children-order (several children in an each block)

### legacy.lifecycle.triggers
- basic: lifecycle-props-trigger (C)
- negative: lifecycle-unrelated-state (C), lifecycle-each-mutation-trigger (assignment of non-state does not trigger)
- boundary: lifecycle-multiple-callbacks (prop not read by the template), lifecycle-each-mutation-trigger (each item mutation)

### legacy.lifecycle.store / update-signals
- basic: lifecycle-store-signal

### legacy.lifecycle.immutable-props
- basic: lifecycle-immutable-props
- boundary: lifecycle-immutable-shared-comparison (a prop changed and changed back in one flush), lifecycle-immutable-spread-removed (EF)

### legacy.lifecycle.self-write
- basic: lifecycle-self-write
- interaction (wave 2): lifecycle-before-update-in-each-child

### legacy.lifecycle.server
- basic: lifecycle-server; dev-lifecycle (server mode)
- afterUpdate (wave 4): lifecycle-after-update-sees-dom (server mode: the callback that copies text does not run)
- interaction (wave 2): lifecycle-before-update-in-each-child (server output keeps the initial value)

## 08-component-api

### legacy.api.v4.new
- basic: component-api-4-new (C)
- boundary: component-api-4-new-options (anchor, context)
- server/hydrate: n/a: `new` is a client API; hydration through `new` follows createClassComponent (create-class-component-hydrate)

### legacy.api.v4.accessors
- basic: component-api-4-new
- boundary: component-api-4-accessors-forced (`accessors={false}` does not remove them; C/H)

### legacy.api.v4.mount / mount-on
- basic: component-api-4-mount, component-api-4-mount-set (C)
- boundary: component-api-4-mount-set-keys (inherited keys, unknown keys; C/H), component-api-4-mount-on-events-option (EF)

### legacy.api.v4.server-render
- basic: component-api-4-server-render
- boundary: component-api-4-server-render-no-options

### legacy.api.create-class-component
- basic: create-class-component
- boundary: create-class-component-options (anchor, context, export accessors)
- modes: create-class-component-hydrate (`hydrate: true`)

### legacy.api.create-class-component-sync
- basic: create-class-component-sync-false (expected failure: reference defect, Annex F)
- async: n/a: tests compiled with `experimental.async` on the client would switch the whole worker process to async mode (see the conventions above)

### legacy.api.v4.set / v4.on / v4.destroy
- set: component-api-4-new, as-class-component-set-on (only the given props)
- on: as-class-component (removal), as-class-component-set-on (order), component-api-4-new, event-type-object-prototype-on (EF)
- destroy: component-api-4-new, component-api-4-new-options (onDestroy runs)

### legacy.api.as-class-component
- basic: as-class-component, as-class-component-set-on

### legacy.api.render / render.options / render.async
- render: as-class-component-render
- options: as-class-component-render-options
- async: as-class-component-render-async (server, `experimental.async`)

### legacy.api.run / run-recursive
- run: legacy-run (C), legacy-run-dependencies (C/H; only the signals read), legacy-run-server
- run-recursive: legacy-run-recursive (dev)

### legacy.api.handlers
- basic: legacy-handlers
- boundary: legacy-handlers-null-and-this, legacy-handlers-stop-immediate
- negative: legacy-handlers-error (C)

### legacy.api.create-bubbler
- basic: legacy-create-bubbler, legacy-create-bubbler-result
- negative: legacy-create-bubbler-outside

### legacy.api.modifiers / passive / server-stubs
- modifiers: legacy-modifier-helpers; boundary legacy-modifier-once-per-handler
- passive: legacy-passive-action; dynamic legacy-passive-action-remove
- server-stubs: legacy-event-helpers-server

### legacy.api.creation-warning
- basic: legacy-component-creation
- boundary: legacy-component-creation-template, legacy-component-creation-module, legacy-component-creation-in-function
- negative: legacy-component-creation-near-miss, legacy-component-creation-not-warned (string key, second argument, named import, `.svelte.js`, no argument)
