# Facet checklist: 06-props

Requirement id -> facet -> tests (directory names under `tests/suite/06-props/`), or `n/a: reason`. Modes are those of each test's `modes` (default client, server, hydrate); "dev" means `compileOptions.dev: true`. All runes of this chapter exist only in runes mode, so the legacy facet only applies where a legacy parent interacts with a runes child.

Tests marked (xfail) fail against the reference implementation and are defect candidates (see the NOTEs in the spec text).

## Shared conventions

### props.bound.own-setter
- positive (own setter on the mount props object writes back): props-bound-own-setter
- negative (inherited setter is not bound): props-bound-own-setter
- modes: client, hydrate; server n/a: `mount` is client-only and server rendering never writes back through the props object

### props.bound.state-proxy
- positive (key present writes through): props-bound-state-proxy
- negative (key absent stays local, property not added): props-bound-state-proxy
- server n/a: as above

## $props: early errors

### props.early.placement
- accepted forms (let/const/var, with other declarators): props-declaration-let, props-declaration-const, props-declaration-var, props-declaration-with-other-declarators
- module script: props-placement-module-script
- .svelte.js module: props-placement-svelte-module
- .svelte.ts module: props-placement-svelte-ts-module
- function declaration body: props-placement-function
- arrow function body: props-placement-arrow-function
- nested block: props-placement-block
- for head: props-placement-for-head
- expression statement: props-placement-expression-statement
- right-hand side of an assignment: props-placement-assignment
- object of a member expression: props-placement-member
- part of a larger initializer (call argument, logical operand): props-placement-nested-in-initializer, props-placement-logical-initializer
- template expression: props-placement-template
- dev/prod: n/a: compile-time check independent of `dev`

### props.early.placement-unbraced
- if without block: props-placement-if-var
- while without block: props-placement-while-var
- labelled statement: props-placement-labelled-var
- export declaration: props-placement-export
- runtime behavior when the statement is not executed: n/a: implementation-defined (Annex E)

### props.decl.kinds
- let / const / var: props-declaration-let, props-declaration-const, props-declaration-var
- other declarators: props-declaration-with-other-declarators
- TypeScript annotation: props-declaration-typescript

### props.early.duplicate
- two declarations: props-duplicate
- same declaration: props-duplicate-same-declaration
- near miss ($props.id() does not count): props-duplicate-with-props-id-ok

### props.early.arguments
- one argument: props-arguments
- near miss (no argument): every accepted props test

### props.early.spread
- spread argument: props-spread-argument
- spread argument that is also misplaced (function, module script): props-spread-argument-in-function, props-spread-argument-module-script

### props.early.spread-precedence
- `$props` in a function, in the module script: props-spread-argument-in-function, props-spread-argument-module-script
- `$props.id` with a pattern target: props-id-spread-argument-placement
- `$bindable` as a variable initializer: bindable-spread-argument-placement
- `$host` outside a custom element: host-spread-argument-not-custom-element
- `$inspect.trace` not the first statement: trace-spread-argument-not-first
- `$inspect` and `.with`: n/a: a spread is allowed in `$inspect(...)`, and `.with(...)` has no placement check

### props.early.identifier
- array pattern: props-invalid-identifier-array
- near miss (identifier and object pattern accepted): props-identifier-ok, props-pattern-forms-ok

### props.early.computed
- computed identifier key: props-invalid-pattern-computed
- computed string-literal key: props-invalid-pattern-computed-literal
- near miss (string and numeric literal keys accepted): props-pattern-forms-ok

### props.early.nested
- nested object / array pattern, nested with default: props-invalid-pattern-nested-object, props-invalid-pattern-nested-array, props-invalid-pattern-nested-with-default
- near miss: props-pattern-forms-ok

### props.early.illegal-name
- `$$foo: foo`: props-illegal-name
- reserved name `$$slots`: props-illegal-name-slots
- boundary `$$` exactly: props-illegal-name-double-dollar-only
- string key `'$$foo'` (xfail): props-illegal-name-string-key
- near miss (single `$`): props-single-dollar-name-ok

### props.early.illegal-member
- identifier form, in the template: props-illegal-member-identifier-template
- identifier form, in the script: props-illegal-member-identifier-script
- rest binding, inside a function: props-illegal-member-rest
- near misses (computed access, single `$`, member of a prop's local binding): props-illegal-member-near-miss-ok

## $props: warnings

### props.warn.custom-element
- identifier form, compile option: props-ce-warning-identifier
- rest property, compile option: props-ce-warning-rest
- identifier form / rest only, `customElement={{}}` without props: props-ce-warning-object-option, props-ce-warning-object-option-rest
- no warning with a props option (compile option and object form): props-ce-props-option-no-warning, props-ce-props-option-object-no-warning
- no warning without rest: props-ce-destructured-no-warning
- no warning when not a custom element: props-identifier-not-ce-no-warning

### props.warn.referenced-locally
- prop local binding: props-referenced-locally-prop
- rest binding: props-referenced-locally-rest
- identifier form (member read, destructuring source): props-referenced-locally-identifier, props-referenced-locally-identifier-member
- state initializer: props-referenced-locally-state-initial
- not in closures, `$derived` or fallbacks: props-referenced-in-closure-no-warning, props-referenced-locally-nested-function-depth
- not for bindable props: props-referenced-locally-bindable-no-warning, props-referenced-locally-nested-function-depth

### props.warn.referenced-locally-inspect
- `$inspect` and `$inspect().with` arguments exempt: props-referenced-locally-inspect
- `.with` callback not exempt: props-referenced-locally-inspect-callback

## $props: runtime

### props.read.value
- shorthand, renamed, string and numeric keys: props-read-values
- unusual and non-ASCII keys: props-read-unusual-keys
- empty-string key (xfail): props-read-empty-string-key
- props passed to mount / render / hydrate: props-read-mount-props
- identity of passed objects preserved (inside each blocks): props-read-identity-in-each
- function values: props-function-value
- with experimental.async, parent awaits: props-after-await

### props.decl.rename
- renamed and string-keyed: props-read-values, props-read-unusual-keys, props-read-empty-string-key (xfail)
- renamed bindable: bindable-bound-member-targets, bindable-bound-export-function

### props.read.current
- read before flush yields the new value: props-read-current
- server n/a: no updates during server rendering

### props.read.reactive
- template read: props-read-reactive
- spread attribute, property added later: props-spread-from-parent
- spread whose prop becomes undefined / defined: props-fallback-spread-reapply
- effect re-runs for the instances whose value changed: props-read-reactive-only-changed (whether an instance whose attribute expression yields an equal value re-runs is not asserted: 15-components specifies attribute getters without memoization)
- value computed by the parent from a SvelteSet: props-read-reactive-spread-array
- each blocks in the child: props-mutate-proxy-by-parent
- legacy-mode parent, `$derived` in the child: props-read-reactive-legacy-parent
- function prop replaced: props-function-value

### props.fallback.undefined
- absent, undefined, null, 0, "": props-fallback-undefined
- false, NaN, -0, 0n, `void 0`, spread without the key: props-fallback-falsy-values
- mount props: props-read-mount-props
- fallback referring to other props (initial values; simple fallbacks): props-fallback-refers-other-props
- function fallback: props-function-value
- bound/unbound matrix: bindable-fallback-matrix
- null bound to a bindable prop with fallback: bindable-bind-null-with-fallback
- legacy parent: props-read-reactive-legacy-parent

### props.fallback.reapply
- defined -> undefined -> defined -> undefined: props-fallback-reapplied
- through a spread: props-fallback-spread-reapply
- fallback depending on another prop (non-simple fallback `double(a)`): props-fallback-refers-other-props-update
- bound value becoming undefined: bindable-bind-undefined-later
- matrix: bindable-fallback-matrix

### props.fallback.init
- evaluated although never read; not evaluated when given (client, server, hydrate): props-fallback-init
- several fallbacks, getter and call: props-fallback-lazy-later

### props.fallback.lazy
- not evaluated when given: props-fallback-lazy, props-fallback-init
- evaluated later, once, when the value becomes undefined: props-fallback-lazy-later
- simple fallbacks: n/a: implementation-defined (Annex E)

### props.fallback.reactive
- local state, read through a call (non-simple): props-fallback-reactive
- module state through a function call: props-fallback-reactive-module-state
- another prop, through a call (non-simple): props-fallback-refers-other-props-update
- simple fallbacks (`n * 10`, `a * 2`): n/a: re-evaluation of a simple fallback is implementation-defined (Annex E)

### props.fallback.memo
- reused when undefined again: props-fallback-memoized, props-fallback-lazy-later

### props.fallback.not-proxied
- object fallback mutation does nothing: props-fallback-not-proxied, bindable-fallback-proxy-vs-plain

### props.reassign.local
- click handler: props-reassign-local
- element binding: props-reassign-element-binding
- during initialization: props-reassign-spread-parent-wins
- bindable prop from a spread of a state object, not bound: props-reassign-local-bindable-spread-state
- inside an effect (not tracked): props-reassign-in-effect-untracked
- per instance in each blocks, reset on re-insertion: props-reassign-reinsert
- non-bindable object reassignment: bindable-fallback-proxy-vs-plain
- server n/a: server rendering evaluates the script once (no later assignments)

### props.reassign.parent-wins
- unchanged write keeps the local value, changed write wins: props-reassign-local
- spread replaced: props-reassign-spread-parent-wins
- accessor object: bindable-bound-accessor-object
- matrix: bindable-fallback-matrix

### props.reassign.fallback
- getter re-run yields undefined: props-reassign-fallback
- spread replaced by one without the key: props-reassign-spread-parent-wins
- simple fallback: n/a: implementation-defined (Annex E)

### props.reassign.element-binding
- input binding on a non-bindable prop: props-reassign-element-binding

### props.reassign.not-proxied
- assigned object not proxied: props-reassign-not-proxied, bindable-fallback-proxy-vs-plain

### props.reassign.for-head
- for-of (xfail): assign-for-of-head
- for-in (xfail): assign-for-in-head

### props.mutate.plain
- plain object mutation: props-reassign-not-proxied
- a setter that writes state (class instance): props-mutate-setter
- bound to `$state.raw` in a runes parent: bindable-bound-raw-state
- store binding (notify path): bindable-mutation-store

### props.mutate.proxy
- child mutates a proxy owned by the parent (dev and prod): props-mutate-state-proxy, props-mutate-state-proxy-production
- parent mutates, child each blocks update: props-mutate-proxy-by-parent
- items of each blocks: props-read-identity-in-each
- through a bound prop: bindable-bound-proxy-mutation

### props.mutate.warning
- warns (dev): props-mutate-state-proxy, props-mutate-warning-computed-literal
- not in production: props-mutate-state-proxy-production
- not when bound: props-mutate-bound-no-warning, bindable-bound-proxy-mutation
- not when absent (fallback): props-mutate-unset-no-warning
- not when the parent passes undefined (fallback), and again when it passes a state proxy later: props-mutate-undefined-no-warning
- renamed prop (xfail, defect shared with 04-state): props-mutate-warning-renamed, 04-state/dev-ownership-mutation-renamed
- component without a parent component (root mounted with a state-proxy prop): 04-state/dev-ownership-mount-root
- non-proxy intermediate value in a longer member chain: props-mutate-warning-deep-chain, 04-state/dev-ownership-path-non-proxy
- positive case with a chain longer than one key: props-mutate-warning-deep-chain
- other computed keys, after local assignment: n/a: implementation-defined (Annex E)

### props.ownership.binding
- warns (dev): props-ownership-invalid-binding
- not when received with bind: props-ownership-binding-chain-no-warning
- not when the fallback is in use: props-ownership-binding-fallback-no-warning
- not when the value is not a state proxy: props-ownership-binding-not-proxy-no-warning
- not in production: props-ownership-binding-production-no-warning

### props.rest.contents
- excluded names, order, `in`: props-rest-contents
- children destructured: props-rest-excludes-children
- numeric key (xfail on client): props-rest-numeric-key
- descriptors, object spread copy: props-rest-descriptors
- mount props: props-read-mount-props
- spread onto an element: bindable-bound-const-accessor-rest
- server: props-rest-server-ordinary-object

### props.identifier.contents
- all props including children: props-identifier-contents
- reserved properties hidden: props-identifier-hides-reserved

### props.rest.reactive
- rest and identifier form: props-rest-contents, props-identifier-contents, props-spread-from-parent

### props.rest.readonly
- rest, dev (error code): props-rest-readonly
- identifier form, dev: props-identifier-readonly
- rest, prod (TypeError): props-rest-readonly-production
- identifier form, prod: props-identifier-readonly-production
- server n/a: the bindings are ordinary objects on the server (props.server.fallback)

### props.rest.reassign
- template not updated: props-rest-reassign
- member read after reassigning the rest binding (xfail client/hydrate): props-rest-reassign-member-read
- member read after reassigning the identifier-form binding (xfail client/hydrate): props-identifier-reassign-member-read
- no compile error or warning: props-rest-reassign-compile

### props.server.fallback
- fallback for undefined, values kept: props-fallback-undefined, props-fallback-falsy-values
- fallback reading other props: props-fallback-refers-other-props
- mount/render props: props-read-mount-props
- rest is an ordinary object: props-rest-server-ordinary-object
- unusual keys: props-read-unusual-keys

## $props.id

### props.id.early.placement
- accepted: props-id-declaration-ok, props-id-placement-other-declarators
- pattern target: props-id-placement-destructure
- expression statement, function, block, member, assignment, nested initializer: props-id-placement-expression-statement, props-id-placement-function, props-id-placement-block, props-id-placement-member, props-id-placement-assignment, props-id-placement-nested-initializer
- module script, .svelte.js, .svelte.ts, template: props-id-placement-module-script, props-id-placement-svelte-module, props-id-placement-svelte-ts-module, props-id-placement-template

### props.id.early.placement-unbraced
- if, labelled, export: props-id-placement-if-var, props-id-placement-labelled-var, props-id-placement-export

### props.id.early.duplicate
- two calls: props-id-duplicate

### props.id.early.arguments
- argument, spread: props-id-arguments, props-id-spread-argument
- spread with a pattern target: props-id-spread-argument-placement

### props.id.early.constant
- const and let reassignment, compound assignment in a function: props-id-reassign-const, props-id-reassign-let, props-id-update-expression

### props.id.string / props.id.unique / props.id.hydration / props.id.client-distinct / props.id.server-unique
- instances in each and if blocks, attributes, hydration reuse, later instances distinct: props-id-unique
- inside svelte:head: props-id-in-head
- stable across prop updates, new id when re-created by a key block: props-id-stable-and-recreated
- after a top-level await (experimental.async): props-id-after-await
- `idPrefix`: n/a: owned by `render` (18-ssr-hydration); the harness cannot pass render options

## $bindable

### bindable.early.location
- variable initializer, other destructuring, expression statement, inside a larger expression, nested pattern, template, .svelte.js: bindable-location-variable, bindable-location-other-destructuring, bindable-location-expression-statement, bindable-location-inside-expression, bindable-location-nested, bindable-location-template, bindable-location-svelte-module, bindable-location-svelte-module-state
- argument of another `$bindable`: bindable-location-bindable-argument
- pattern destructuring the identifier-form binding: bindable-location-identifier-form
- near miss: bindable-location-ok

### bindable.early.arguments
- two arguments: bindable-arguments-length
- spread: bindable-spread-argument
- spread as a variable initializer: bindable-spread-argument-placement

### bindable.bound.read
- state variable: bindable-two-way
- accessor object: bindable-bound-accessor-object
- store member: bindable-bound-store-member
- legacy parent: bindable-legacy-parent-bind
- after a top-level await: bindable-after-await
- export function with the prop name: bindable-bound-export-function

### bindable.bound.write
- state variable: bindable-two-way
- nested state member, renamed: bindable-bound-member-targets
- accessor object, accessor object created by a const tag: bindable-bound-accessor-object, bindable-bound-const-accessor-rest
- store member: bindable-bound-store-member
- `$state.raw` reassignment: bindable-bound-raw-state
- mount props state proxy: props-bound-state-proxy
- during initialization (client and server): bindable-initial-write
- writing undefined: bindable-fallback-matrix, bindable-bind-undefined-without-fallback
- null value: bindable-bind-null-with-fallback
- legacy parent: bindable-legacy-parent-bind
- after a top-level await: bindable-after-await

### bindable.unbound.local
- local until the parent changes: bindable-unbound-local, bindable-bound-member-targets, bindable-bound-accessor-object, bindable-fallback-matrix, props-reassign-spread-parent-wins

### bindable.fallback.unbound
- absent, undefined, bound: bindable-fallback

### bindable.fallback.proxy
- object and array fallback mutation updates: bindable-fallback-proxy-vs-plain, props-mutate-unset-no-warning

### bindable.assign.proxy
- object assigned then mutated: bindable-assigned-proxied, bindable-fallback-proxy-vs-plain

### bindable.bind-undefined
- prod and dev error: bindable-bind-undefined-with-fallback, bindable-bind-undefined-with-fallback-dev
- renamed prop: bindable-bind-undefined-renamed
- no fallback: no error: bindable-bind-undefined-without-fallback
- null: no error: bindable-bind-null-with-fallback
- undefined later: no error: bindable-bind-undefined-later
- server: n/a: implementation-defined (Annex E)
- simple fallback evaluating to undefined: n/a: implementation-defined (Annex E)

### bindable.mutation
- no warning for a bound proxy: props-mutate-bound-no-warning, bindable-bound-proxy-mutation

### bindable.mutation.notify
- store binding: bindable-mutation-store
- store binding through a component in between: bindable-mutation-store-grandchild
- legacy parent: bindable-mutation-legacy-parent
- negative (runes parent, not a store), setter call observed through a function binding: bindable-mutation-function-binding-no-setter
- negative, raw state (DOM only): bindable-bound-raw-state

### bindable.not-bindable
- bind: on a non-bindable prop, dev: bindable-bind-non-bindable
- matrix (bound defined and undefined): bindable-fallback-matrix

### bindable.server.writeback
- undefined parent value written back: bindable-initial-write
- defined parent value not written back: bindable-server-defined-no-writeback
- function binding, content before the component element (EF): bindable-server-function-binding

## $host

### host.early.placement
- .svelte.js, .svelte.ts, module script: host-placement-svelte-module, host-placement-svelte-ts-module, host-placement-module-script
- not a custom element (in a function, as a statement): host-placement-not-custom-element, host-placement-instance-not-custom-element
- accepted with the compile option, with svelte:options, in the script, effects and template: host-custom-element-option-ok, host-svelte-options-ok, host-template-and-effect

### host.early.arguments
- argument, spread, argument checked before placement: host-arguments, host-spread-argument, host-arguments-not-custom-element
- spread checked before placement: host-spread-argument-not-custom-element

### host.value
- event handler: host-custom-element, host-event-dispatch
- instance script, effect, template: host-template-and-effect
- without a shadow root (`shadow: 'none'`), instance script and template: host-custom-element-no-shadow
- no other use of props (xfail): host-only-rune
- server, hydrate: n/a: custom elements are created only in the browser

### host.not-custom-element
- mount, hydrate, server: host-not-instantiated-as-custom-element
- child component: host-as-child-component

## $inspect

### inspect.early.arguments
- no argument, no argument with `.with`: inspect-no-arguments, inspect-with-inspect-no-arguments
- spread allowed, placements anywhere: inspect-spread-argument-ok, inspect-placements-ok

### inspect.with.early.arguments
- zero, two, spread: inspect-with-no-arguments, inspect-with-two-arguments, inspect-with-spread-argument

### inspect.production
- neither the inspected expressions nor the callback expression evaluated (both with side effects): inspect-production-noop
- after a top-level await (experimental.async): inspect-after-await-production

### inspect.with.init
- timing relative to surrounding statements: inspect-with-init-update
- derived, async derived: inspect-with-derived, inspect-with-async-derived
- module `$effect.root`: inspect-module
- declarator form (xfail): inspect-with-declarator-dev
- cyclic values: inspect-snapshot-cycle

### inspect.with.update
- synchronous, several values: inspect-with-init-update
- derived, async derived: inspect-with-derived, inspect-with-async-derived
- nested literals, new properties, SvelteMap/SvelteSet, array splice: inspect-with-nested-literal, inspect-deep-new-property, inspect-svelte-map-set, inspect-deep-array-splice
- callback reads untracked: inspect-with-callback-untracked

### inspect.deep
- deep state: inspect-deep
- literals, new property, collections, splice: inspect-with-nested-literal, inspect-deep-new-property, inspect-svelte-map-set, inspect-deep-array-splice

### inspect.unchanged
- equal write: inspect-deep
- derived whose value does not change: inspect-with-derived-unchanged
- commit of a fork that writes the present value (EF): inspect-fork-same-value

### inspect.fork
- discarded fork, unrelated flush after discard, committed fork: inspect-fork
- unrelated write flushed while the fork is pending, then commit: inspect-fork-pending

### inspect.snapshot
- proxy copied: inspect-snapshot
- cycles, collections, literals: inspect-snapshot-cycle, inspect-svelte-map-set, inspect-with-nested-literal
- server: n/a: server values are not snapshotted (inspect.server.with)

### inspect.snapshot.no-tojson
- class with toJSON, shared copy: inspect-snapshot-no-tojson

### inspect.with.callback-evaluation
- evaluated on every call: inspect-with-callback-evaluation
- untracked: inspect-with-callback-untracked

### inspect.unsafe-mutation
- state write in the callback: inspect-unsafe-mutation

### inspect.no-referenced-locally
- props, reassigned state: props-referenced-locally-inspect, inspect-no-referenced-locally-state

### inspect.orphan
- event handler: inspect-orphan

### inspect.destroy
- component destroyed: inspect-destroyed
- destroyed while the prop getter would throw: inspect-destroyed-prop-getter-throws
- `$effect.root` destroyed: inspect-module
- evaluated when the effect is already destroyed: n/a, implementation-defined (Annex E)

### inspect.exception
- throwing expressions, then recovery by a later evaluation that does not throw: inspect-exception
- no error reported on destruction: inspect-destroyed-prop-getter-throws

### inspect.value
- prod (xfail), dev, declarator (xfail): inspect-expression-value, inspect-expression-value-dev, inspect-with-declarator-dev
- member call on the rune (`$inspect(x).foo()`): dev TypeError: inspect-member-call-dev; prod (xfail): inspect-member-call-production

### inspect.server.with
- init call, callback evaluation order: inspect-with-init-update, inspect-with-callback-evaluation

### Output of plain `$inspect` (runtime-runes/inspect, inspect-multiple, inspect-console-trace, inspect-derived-3, inspect-derived-4, inspect-recursive)
- n/a: the console output of `$inspect` without `.with` is implementation-defined (Annex E); the behaviors these samples check are ported with `.with` above

## $inspect.trace

### inspect.trace.early.placement
- top level, not first statement, after a directive, twice, nested block, arrow expression body, as an expression: trace-top-level, trace-not-first-statement, trace-after-directive, trace-twice, trace-nested-block, trace-arrow-expression-body, trace-as-expression
- accepted placements, module: trace-placements-ok, trace-placement-svelte-module-ok

### inspect.trace.early.generator
- generator (prod, dev, module), async generator: trace-generator, trace-generator-dev, trace-generator-svelte-module, trace-async-generator

### inspect.trace.early.arguments
- two arguments, spread: trace-arguments-length, trace-spread-argument
- spread when not the first statement: trace-spread-argument-not-first

### inspect.trace.transparent
- derived (dev, prod, server): trace-transparent, trace-production-noop
- self-writing effect (dev, prod): trace-transparent-writes, trace-transparent-production-writes
- nested traced functions, class private state, store: trace-transparent-nested
- async function (value and rejection): trace-transparent-async
- null state: trace-transparent-null-state
- a parameter declared again with var (EF): trace-var-parameter
- trace output (runtime-runes/inspect-trace*, inspect-trace-circular-reference, inspect-trace-each, inspect-trace-fork): n/a: implementation-defined (Annex E)

### inspect.trace.label
- evaluated once per invocation (client), never on the server: trace-label-development
- async function, exactly once per invocation: trace-label-async
- throwing body: trace-label-throw
- state variable in the label (EF): trace-label-state

### inspect.trace.production
- no evaluation, no output: trace-production-noop, trace-transparent-production-writes
