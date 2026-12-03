# Facet checklist: 12-events

Requirement id -> facet -> tests (directory names under `tests/suite/12-events/`), or `n/a: reason`.
Facets: **basic** positive case; **edge** boundary values and edge inputs; **neg** negative and error paths; **modes** client/server/hydrate, dev/prod, runes/legacy, experimental.async; **inter** interactions with other constructs; **dyn** dynamic updates; **steps** algorithm branches with an observable effect.

Runtime tests run in client, server and hydrate unless their `modes` say otherwise (the reason is in the description). "prod" is the default (`dev: false`).

## sec-event-attributes

### event.attr.case-sensitive
- basic: case-sensitive-prefix-compile, case-sensitive-prefix-attribute
- edge: `On`, `ON` prefixes: case-sensitive-prefix-compile, case-sensitive-prefix-attribute; `onClick` (prefix fine, type keeps case): type-case-preserved
- neg: not an event attribute for the mixed-syntaxes error: mixed-near-miss-case; not subject to the early error: invalid-handler-near-miss-on
- modes: runes (case-sensitive-prefix-attribute), legacy (mixed-near-miss-case); client/server/hydrate: case-sensitive-prefix-attribute
- inter: svelte:element and spreads: see event.spread.other-case
- dyn: n/a: the classification is static

### event.attr.quoted
- basic: quoted-expression, quoted-expression-single
- edge: white space inside the quotes makes it text: invalid-handler-whitespace, invalid-handler-whitespace-trailing; quoted String literal expression: invalid-handler-near-miss-literal
- neg: invalid-handler-mixed, invalid-handler-two-expressions
- modes: runes (quoted-expression), legacy (quoted-expression-legacy, mixed-quoted)
- inter: counts for mixed_event_handler_syntaxes: mixed-quoted; compile-only near miss: invalid-handler-near-miss-quoted
- dyn: n/a: static

### event.attr.shorthand
- basic: shorthand
- edge: non-delegated type and capture-suffixed name: shorthand-non-delegated
- neg: undeclared identifier warns: global-reference-shorthand
- modes: runes (shorthand); legacy: n/a beyond event.handler.reevaluated (legacy-mode uses the long form; the shorthand is purely syntactic)
- inter: shorthand inside each/snippet: global-reference-nested, global-reference-near-miss-template
- dyn: covered by event.handler.reevaluated (handler-reevaluated-props uses `onclick={onclick}`)

### event.attr.type
- basic: type-case-preserved
- steps (IsDelegatedEventType is case-sensitive, so `onClick`, `onCLICK`, `onInput` use a managed listener; non-bubbling events reach them): type-case-not-delegated
- edge: hyphen, upper case, non-ASCII, digits, underscore, a lone hyphen: type-edge-names; `capture` inside the name: capture-suffix-edges; empty type: event.attr.empty-type
- neg: other types do not trigger: type-case-preserved, type-edge-names
- modes: runes, all three DOM modes; legacy: n/a: the mapping is mode-independent and covered for legacy by legacy-mode
- inter: spreads: spread-handler; svelte:element: svelte-element-events
- dyn: n/a: static

### event.attr.capture
- basic: capture-suffix
- edge: only the last suffix is stripped (`onclickcapturecapture`), non-delegated type with suffix: capture-suffix-edges; shorthand: shorthand-non-delegated
- neg: `oncapturex` is not capture: capture-suffix-edges
- modes: runes all modes; legacy: delegate-legacy-mode
- inter: spread capture handlers: spread-handler, spread-update-capture; svelte:element: svelte-element-events
- dyn: spread-update-capture

### event.attr.pointer-capture
- basic: pointer-capture-names
- edge: `onlostpointercapturecapture` (capture phase): pointer-capture-names
- neg: `gotpointer` / `lostpointer` events do not trigger: pointer-capture-names
- modes: runes, all modes; other modes n/a: static mapping
- inter, dyn: n/a: static mapping

### event.attr.empty-type
- basic: empty-type
- edge: `oncapture`: empty-type
- neg: event `capture` does not trigger: empty-type
- inter: spread key `on`, svelte:element `on`: spread-key-on
- modes/dyn: n/a: static mapping

### event.early.invalid-handler
- basic: invalid-handler-text
- edge: empty text: invalid-handler-empty-text; no value: invalid-handler-no-value; mixed text: invalid-handler-mixed; two expressions: invalid-handler-two-expressions; whitespace: invalid-handler-whitespace, invalid-handler-whitespace-trailing; capture-suffixed name: invalid-handler-capture-name
- neg (near misses that compile): name exactly `on` and other prefix cases: invalid-handler-near-miss-on; component attributes: invalid-handler-near-miss-component; quoted single expression: invalid-handler-near-miss-quoted; String literal in braces: invalid-handler-near-miss-literal
- order of errors: runes `{a}{b}` -> attribute_unquoted_sequence: invalid-handler-unquoted-chunks-runes; runes `{a, b}` -> attribute_invalid_sequence_expression: invalid-handler-sequence-runes; legacy `{a}{b}`: invalid-handler-unquoted-chunks-legacy; legacy `{a, b}` is accepted and evaluates to its last element: legacy-sequence-handler
- modes: runes (most), legacy: invalid-handler-legacy, invalid-handler-unquoted-chunks-legacy
- inter: svelte:element: invalid-handler-svelte-element; custom element: invalid-handler-custom-element; nested in snippet/each/if: invalid-handler-nested; special elements: n/a: rejected by 16-special-elements rules
- dyn: n/a: compile time

### event.early.mixed
- basic: mixed-same-element, mixed-different-elements
- edge: attribute named exactly `on`: mixed-attribute-named-on; quoted form: mixed-quoted; svelte:element on either side: mixed-svelte-element, mixed-svelte-element-attribute; nested constructs: mixed-nested-constructs
- neg: components: mixed-near-miss-component, mixed-near-miss-callback-prop; special elements: mixed-near-miss-window, mixed-near-miss-special-attribute; other case of the prefix: mixed-near-miss-case
- modes: runes (mixed-runes), legacy (mixed-quoted, mixed-svelte-element-attribute, ...)
- dyn: n/a: compile time

### event.warn.global-reference
- basic: global-reference-shorthand, global-reference-explicit
- edge: parenthesized identifier: global-reference-explicit; capture-suffixed and custom names: global-reference-capture-name; nested blocks: global-reference-nested
- neg: declared (instance, prop, function): global-reference-near-miss; import: global-reference-near-miss-import; template declarations and module script: global-reference-near-miss-template; `let:`: global-reference-near-miss-let; not an identifier, or a different identifier: global-reference-near-miss-expressions; attribute exactly `on` on a regular element/svelte:element: global-reference-near-miss-on; components: global-reference-near-miss
- inter: svelte:element: global-reference-svelte-element; svelte:window/document/body: global-reference-window, global-reference-special-on, 16-special-elements/*-global-event-reference
- modes: legacy (global-reference-shorthand has no runes), runes (others)
- dyn: n/a: compile time

### event.handler.function
- basic: handler-function-literal
- created once (state stored on the function persists across dispatches, delegated and non-delegated): handler-function-created-once
- edge: async arrow and async function expression stay async, in dev and prod: handler-async-arrow-dev, handler-async-arrow-prod; variable names that could clash with generated code: handler-identifier-names
- neg: n/a: no error path
- modes: dev/prod: handler-arrow-lexical-this-dev/-prod, handler-async-arrow-*; runes; legacy: legacy-mode (arrow handlers)
- inter: keyed each closures: attach-in-each-keyed-reorder; @const: handler-reevaluated-const-tag
- dyn: attach-in-each-keyed-reorder

### event.handler.arrow-lexical
- basic: handler-arrow-lexical-this-prod
- modes: dev (expected failure, reference defect, see the NOTE): handler-arrow-lexical-this-dev
- edge/neg/inter/dyn: n/a: a single property of arrow functions; the `arguments` part is checked together with `this` in the same tests

### event.handler.reevaluated
- basic: handler-reevaluated (member expression, $state)
- edge: prop with/without default and $derived: handler-reevaluated-props; store: handler-reevaluated-store; imported object member: handler-reevaluated-imported-member; legacy sequence expression: legacy-sequence-handler; identifier after top-level await: handler-async-blocker
- neg: non-reactive declarations and globals: n/a: implementation-defined (Annex E)
- modes: dev: handler-reevaluated-dev; legacy (reassigned let, exported props): legacy-mode, handler-reevaluated-legacy-prop; experimental.async: handler-async-blocker
- inter: each item / index access: handler-reevaluated-each-item; snippet parameter: handler-reevaluated-snippet-param; @const: handler-reevaluated-const-tag; each context shadowing: handler-each-shadowing
- dyn: every test above changes the value and dispatches again

### event.handler.imports
- basic: handler-import-live
- edge: member of an imported object: handler-reevaluated-imported-member
- modes: client only (module state is shared between modes); prod
- neg/inter/dyn: n/a: a single rule; dynamic by construction

### event.handler.memoized
- basic: handler-call-lazy
- edge: call whose callee is $state and whose result is accessed by member; method of a $derived object: handler-memoized-member-callee
- neg: the call throws at dispatch, not at creation, and recovers: handler-memoized-throws
- modes: dev: handler-call-lazy-dev; server never evaluates: server-omits-event-attributes
- inter: keyed each with reorder: handler-memoized-in-each
- dyn: all tests change the inputs of the expression

### event.handler.nullish
- basic: handler-nullish
- edge: capture-suffixed and non-delegated, $state that switches function -> undefined: handler-nullish-prod; sequence/conditional without side effects in dev: dev-warning-side-effect-kinds
- neg: with side effects a warning is emitted: dev-warning-side-effect-kinds, dev-warning-invalid-handler
- modes: dev (handler-nullish), prod (handler-nullish-prod)
- dyn: handler-nullish-prod

### event.handler.not-callable
- basic: handler-not-callable
- edge: true, 0, '', Symbol, plain object: handler-not-callable-kinds; number prop: dev-warning-prop-value
- neg: objects with `call`/`apply`: n/a: implementation-defined (Annex E)
- modes: prod (handler-not-callable, handler-not-callable-kinds), dev (dev-warning-branches, dev-warning-prop-value); server: n/a (never dispatched)
- dyn: handler-not-callable (value changes from a String to a number)

### event.handler.this-and-arguments
- basic: handler-this-and-arguments
- edge: capture-suffixed handler, svelte:element, dev mode: handler-this-capture-dev
- inter: delegated and direct use of one function: handler-module-shadowing
- neg/dyn: n/a

### event.handler.untracked
- basic: handler-untracked (from an effect)
- edge: from a $derived: handler-untracked-derived; from a template expression: handler-dispatched-during-render
- neg: no state_unsafe_mutation is thrown: handler-untracked-derived, handler-dispatched-during-render
- dyn: handler-untracked, handler-untracked-derived (later state changes do not re-run the reaction)
- steps (ActiveReaction/ActiveEffect restored after a delegated and a managed handler: the effect and the derived still track what they read afterwards): handler-untracked-restored

### event.handler.dev-warning
- basic: dev-warning-invalid-handler
- edge: throwing evaluation, String, number, non-delegated type, svelte:window: dev-warning-branches; prop value: dev-warning-prop-value; assignment/sequence/call/conditional/null: dev-warning-side-effect-kinds
- neg: prod is silent: dev-warning-prod-silent; nullish without side effects: handler-nullish, dev-warning-side-effect-kinds
- modes: dev and prod; spread and svelte:element: n/a: implementation-defined (Annex E)

### event.attach.delegated
- basic: attach-delegated, delegated-types (every delegated type)
- inter: each (attach-in-each-keyed-reorder), if (attach-reinserted), children snippet of a component, svelte:boundary, key block (attach-in-nested-constructs), shadow root (delegate-shadow-root), late registration (delegate-late-registration-import)
- modes: legacy: legacy-mode, delegate-legacy-mode
- dyn: attach-reinserted, attach-in-nested-constructs (key re-creation)

### event.attach.direct
- basic: attach-direct
- edge: other case of a delegated type (`onClick`, `onCLICK`, `onInput`) is not delegated: type-case-not-delegated
- edge: capture suffix on a delegated type: attach-direct, capture-suffix; non-bubbling non-delegated event: delegate-bubbles-only-contrast
- inter/dyn: as for event.attach.delegated (same tests dispatch a custom `ping`)
- modes: legacy-mode

### event.attach.passive
- basic: passive-touch (regular element, delegation root)
- edge: special elements, touchend not passive: passive-touch-special
- modes: client only (the tests observe addEventListener calls of a nested mount)

### event.attach.custom-event
- basic: attach-custom-event
- edge: hyphenated / non-ASCII names: type-edge-names, custom-element-events
- inter: spreads: spread-custom-types

### event.attach.before-actions
- basic: attach-before-actions (non-delegated types)
- edge: delegated type (click dispatched by `use:` and by an attachment, also reaching an ancestor's handler): attach-before-actions-delegated
- inter: spread and svelte:element: attach-before-actions-spread
- modes: client and hydrate (actions do not run on the server)

### event.attach.after-bindings
- basic: attach-after-bindings-delegated
- edge: handler written before the binding; checkbox `change`; spread on the element: attach-after-bindings-checkbox
- neg/known defect: non-delegated `toggle`: attach-after-bindings-non-delegated (expected failure)

### event.attach.timing
- basic: attach-timing-pointer
- dyn: element created after mount and re-created: attach-reinserted

### event.attach.teardown-media
- basic: teardown-media (video, if block)
- edge: audio in a keyed each block, sibling kept: teardown-media-audio-each; svelte:document of an unmounted component: managed-pointer-unmount-before-added
- other elements: n/a: implementation-defined (Annex E)

### event.server.omitted
- basic: server-omits-event-attributes
- edge: element with spread and svelte:element: server-omits-spread-svelte-element; legacy, quoted, custom element: server-omits-event-attributes-legacy

## sec-event-delegation

### event.delegate.bubbles-only
- basic: delegate-bubbles-only
- edge: contrast with a non-delegated type and with bubbles: true: delegate-bubbles-only-contrast

### event.delegate.path-order
- basic: delegate-path-order
- edge: ancestors with actions and non-delegated attributes: delegate-path-order-actions; closed shadow root nested: delegate-closed-shadow-root-nested (expected failure)
- modes: legacy: delegate-legacy-mode

### event.delegate.after-native
- basic: attach-delegated
- edge: native listener on the document and on an ancestor inside the target: delegate-native-listeners-current-target
- modes: legacy: delegate-legacy-mode

### event.delegate.root-listener-order
- basic: delegate-root-listener-order
- edge: managed listeners on the target after mount are not reached when a handler stops propagation: delegate-stop-managed-variants

### event.delegate.capture-first
- basic: capture-suffix
- modes: legacy: delegate-legacy-mode

### event.delegate.managed-boundary
- basic: delegate-managed-boundary
- edge: special elements: delegate-special-elements; redispatch on the managed node: delegate-stop-managed-variants
- steps (AddManagedListener 1.a `? DispatchDelegated`: a descendant's handler throws, the managed handler is not called, the error is reported from that listener): delegate-errors-managed-boundary

### event.delegate.same-node
- basic: delegate-same-node

### event.delegate.stop
- basic: delegate-stop (stopPropagation and stopImmediatePropagation)
- edge: dynamic toggle of stopping: delegate-path-order-actions; special elements: delegate-special-elements
- modes: legacy: delegate-legacy-mode

### event.delegate.stop-managed
- basic: delegate-stop-managed
- edge: stopImmediatePropagation in managed and delegated handlers, capture listeners: delegate-stop-managed-variants; nested root: delegate-stop-managed-nested-root

### event.delegate.native-stop
- basic: delegate-native-stop
- edge: delegate-stop-managed-variants (native listener between managed listeners)

### event.delegate.current-target
- basic: delegate-current-target
- edge: native listeners see the DOM value before and after: delegate-native-listeners-current-target

### event.delegate.disabled
- basic: delegate-disabled
- edge: expando `disabled` on a div, disabled fieldset, toggled `disabled`: delegate-disabled-property

### event.delegate.errors
- basic: delegate-errors
- edge: falsy thrown values: delegate-errors-falsy (expected failure)
- modes: dev: delegate-errors-dev
- inter: thrown while running on behalf of a managed listener: delegate-errors-managed-boundary

### event.delegate.outside-root
- basic: delegate-outside-root
- other documents: n/a: implementation-defined (Annex E)

### event.delegate.late-registration
- basic: delegate-late-registration-import, delegate-late-registration-spread
- modes: client only. Delegated types stay registered for the whole worker process, so hydrate mode (run after client mode of the same test in the same worker) would not exercise late registration. Client mode exercises it only while no test that sorts earlier in the same worker uses `contextmenu` or `dblclick` (none does today: only delegated-types, which sorts after both); a new test using these types must sort after them or the two tests become vacuous.

### event.delegate.shadow-root
- basic: delegate-shadow-root

### event.delegate.nested-roots
- basic: delegate-nested-roots
- edge: closed shadow root: delegate-closed-shadow-root-nested (expected failure); managed listeners in a nested root: delegate-stop-managed-nested-root

### event.delegate.redispatch
- basic: delegate-redispatch
- edge: after a stop: delegate-redispatch-after-stop; into another root: delegate-redispatch-other-root-after-stop (expected failure); same object on a node with managed listeners: delegate-stop-managed-variants

### event.delegate.this
- basic: handler-this-and-arguments
- edge: delegated spread handlers and svelte:element: spread-this-and-arguments-delegated
- modes: dev: handler-this-capture-dev

### event.managed.pointer-timing
- basic: attach-timing-pointer
- neg: removed before added: managed-pointer-removed-before-added; component unmounted before added (wheel, pointerdown): managed-pointer-unmount-before-added

## sec-event-spread

### event.spread.handler
- basic: spread-handler
- edge: key `on`: spread-key-on; custom types after a spread: spread-custom-types; custom element: custom-element-spread-events
- modes: legacy $$restProps: spread-legacy-rest-props; experimental.async: spread-async-blocker
- inter: keyed each: spread-in-each
- dyn: spread-reapply-keeps-handler

### event.spread.delegated
- basic: spread-handler
- edge: late key: delegate-late-registration-spread; delegated + capture together: spread-update-capture

### event.spread.evaluation
- basic: spread-evaluation (element with spread); svelte:element: svelte-element-events

### event.spread.update
- basic: spread-update
- edge: capture handler removed: spread-update-capture; falsy values: spread-update-from-falsy, spread-update-falsy-to-null (expected failures)
- modes: dev: spread-update-dev; legacy: spread-legacy-rest-props
- inter: each: spread-in-each; components: component-forward-dynamic; svelte:element tag changes: svelte-element-events-update; re-computation of the merged object: spread-reapply-keeps-handler

### event.spread.precedence
- basic: spread-precedence (delegated type)
- edge: types run by a managed listener (`onping`, `onclickcapture`), both orders, element with spread and svelte:element: spread-precedence-managed
- inter: through component props: spread-precedence-component

### event.spread.other-case
- basic: spread-two-code-point-keys
- neg (function values under `OnClick`, `ONclick`, `oNping`, `ONPING` are not called for click/Click/ping/PING): spread-other-case-dispatch
- edge: svelte:element attributes: spread-other-case-svelte-element (client only; server is Annex E)

### event.spread.not-callable
- basic: spread-not-callable
- edge: svelte:element: spread-not-callable-svelte-element

### event.spread.passive
- basic: spread-passive (client only; asserts that no element listener requests `passive: true` and that each capture handler has a listener, not the number or order of the calls)

### event.spread.this-and-arguments
- basic: spread-update (managed)
- edge: delegated spread handlers (`onclick`, `oninput`) and a delegated svelte:element handler: spread-this-and-arguments-delegated
- modes: dev: spread-update-dev, handler-this-capture-dev (svelte:element)

### event.spread.server
- basic: spread-server
- edge: svelte:element: spread-server-svelte-element; key `on`: n/a: implementation-defined (Annex E)

## sec-event-other-elements

### event.component.prop
- basic: component-prop
- edge: no value / text value: invalid-handler-near-miss-component; legacy: component-forward-legacy, component-no-listener-variants

### event.component.no-listener
- basic: component-prop
- edge: legacy child, rest props kept but unused, capture and custom names: component-no-listener-variants

### event.component.forward
- basic: component-forward
- dyn: component-forward-dynamic
- modes: legacy: component-forward-legacy, spread-legacy-rest-props
- inter: precedence: spread-precedence-component

### event.svelte-element
- basic: svelte-element-events
- edge: `on`: spread-key-on; non-callable: spread-not-callable-svelte-element; other case: spread-other-case-svelte-element
- dyn: tag and handler change, removal: svelte-element-events-update
- modes: experimental.async: spread-async-blocker; server: spread-server-svelte-element
- edge: attribute `on` written as text or as a String expression (client: no attribute, TypeError for type ""): svelte-element-on-text (client only; the server side is Annex E)
- inter: precedence with a spread: spread-precedence-managed; delegated this/arguments: spread-this-and-arguments-delegated

### event.custom-element
- basic: custom-element-events (also checks that the `onclick` IDL attribute stays null, so the handler is not set as a property)
- edge: spread: custom-element-spread-events (same check); early error: invalid-handler-custom-element; server: server-omits-event-attributes-legacy

### event.special.after-delegated
- basic: delegate-special-elements

### event.special.parent-first
- basic: special-parent-first

### event.special.failed-mount-teardown
- basic: special-failed-mount-teardown; hydration recovery: special-hydration-recover

## sec-event-replay

All replay tests are hydrate-only (the behavior concerns server-rendered HTML) or ssr-only.

### event.replay.server
- basic (negative only; the attributes are implementation-defined): replay-server-scope, replay-server-near-miss, replay-server-capture-near-miss

### event.replay.attributes-removed
- basic: replay-attributes-removed
- edge: link/embed/object/track: replay-other-elements; style/script nested in the template: replay-style-script; legacy, nested: replay-legacy-nested-dev

### event.replay.dispatch
- basic: replay-dispatch
- edge: error: replay-error; spread: replay-spread; action: replay-action-last; other elements: replay-other-elements, replay-style-script (style, script); the same Event object (not a new one) for an attribute, a spread handler and an action: replay-same-object
- n/a: `iframe`: the DOM used by the harness cannot create an iframe window; `body`: the HTML parser does not create an element for a `body` start tag inside the body (it merges its attributes into the existing body), so server-rendered HTML cannot contain a `body` element inside the mount target to hydrate
- modes: legacy + dev, inside each/if and a child component: replay-legacy-nested-dev

### event.replay.most-recent
- basic: replay-action-last (load then error)
- edge: two load events: replay-most-recent-load-twice; the replayed object is the second one: replay-same-object

### event.replay.disconnected
- basic: replay-disconnected

## Svelte test samples

Ported (source sample -> test):
- runtime-runes/dynamic-event-handler, dynamic-hof-delegated-event -> handler-memoized-member-callee
- runtime-runes/event-attribute-after-binding -> attach-after-bindings-checkbox
- runtime-runes/event-attribute-after-spread, event-attribute-after-spread-2 -> spread-custom-types
- runtime-runes/event-attribute-delegation, event-attribute-delegation-3 -> delegate-path-order-actions
- runtime-runes/event-attribute-delegation-6 -> handler-each-shadowing
- runtime-runes/event-attribute-delegation-8, event-prop-current-target -> delegate-native-listeners-current-target
- runtime-runes/event-attribute-import -> handler-reevaluated-imported-member
- runtime-runes/event-attribute-not-hoistable -> handler-module-shadowing
- runtime-runes/event-attribute-spread-collision (without `on:`) -> spread-precedence-component
- runtime-runes/event-attribute-spread-update -> spread-update-capture
- runtime-runes/event-cleanup-before-attachment -> managed-pointer-unmount-before-added
- runtime-runes/event-context -> handler-dispatched-during-render
- runtime-runes/event-handler-async-delegated -> handler-async-arrow-dev, handler-async-arrow-prod
- runtime-runes/event-handler-component-invalid-warning (number value instead of `count++`) -> dev-warning-prop-value
- runtime-runes/event-on-nested-root -> delegate-stop-managed-nested-root
- runtime-runes/event-on-stop-propagation -> delegate-stop-managed-variants
- runtime-runes/event-spread-rerun -> spread-reapply-keeps-handler
- runtime-runes/event-without-params-clash -> handler-identifier-names
- runtime-runes/event-global-mount-error-cleanup -> special-failed-mount-teardown
- runtime-runes/event-global-hydration-error-cleanup -> special-hydration-recover
- runtime-runes/destructure-derived-event -> handler-reevaluated-const-tag

Already covered by existing tests (not ported again):
- event-attribute, event-attribute-template -> shorthand, handler-function-literal
- event-attribute-bubble -> handler-reevaluated-props
- event-attribute-capture, event-attribute-delegation-7 -> capture-suffix
- event-attribute-delegation-2 -> delegate-stop
- event-attribute-not-reactive -> handler-reevaluated
- event-attribute-spread, remove-spreaded-handlers -> spread-update
- event-attribute-spread-capture -> spread-handler, spread-update-capture
- event-spread-timing -> attach-before-actions-spread
- event-listener-moved-outside-container -> delegate-outside-root
- event-media-element-cleanup -> teardown-media
- event-propagation-with-error -> delegate-errors
- event-handler-invalid-values, event-handler-invalid-warning -> dev-warning-branches, dev-warning-invalid-handler (the `state_unsafe_mutation` part depends on memoization, Annex E)
- undefined-event-handler -> handler-nullish
- async-event-handler-blockers -> handler-async-blocker
- event-on, event-on-2 -> delegate-stop-managed, delegate-same-node
- runtime-browser/browser-events-ending-with-capture -> pointer-capture-names
- validator/event-attribute -> invalid-handler-text, invalid-handler-near-miss-component
- validator/global-event-reference -> global-reference-explicit, global-reference-near-miss
- validator/global-event-reference-special-elements -> 16-special-elements/*-global-event-reference
- server-side-rendering/spread-attributes-event-handler-xss (on-prefixed keys) -> spread-server, spread-server-svelte-element

Not ported (out of scope of this chapter):
- `on:` directive samples (event-attribute-delegation-4, -5, dynamic-event-handler-2, -3, event-arguments, event-arguments-2, event-exported, event-listener-spread, event-used-in-component-and-element, hydration/event-handler, runtime-legacy/event-handler-*, component-event*, window-event*, document-event, dynamic-element-event-handler*): Annex B (91-legacy)
- event-attribute-window: 16-special-elements
- event-on-3, event-import-no-param-hoisting, event-store-no-hoisting, event-attribute-rest-prop, event-prop-reference: compiler hoisting regressions whose observable behavior is ordinary scoping, module bindings, stores or props (03-scoping, 06-props), not event semantics
- server-side-rendering/dynamic-element-xss-prevention: `dynamic_element_invalid_tag` belongs to 16-special-elements
- server-side-rendering/spread-attributes-event-handler-xss (keys with leading white space or empty names): invalid attribute names belong to 02-markup
- deferred-events-consistency*, transition-*-events, animate-no-transition-events, error-boundary-reset-onerror, runtime-legacy/*-prevents-loop, a11y-*-events: other chapters (07, 13, 16, 91, 92)
