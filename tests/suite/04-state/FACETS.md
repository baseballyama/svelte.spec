# Facet checklist: 04-state

This file lists, for every requirement of `spec/04-state`, the facets that apply to it (CONTRIBUTING.md section 6.3, completeness in the test262 sense) and the tests that cover each one, or the reason a facet does not apply. The `tests` line of each entry lists every test whose `spec` field names the requirement; keep this file in sync when adding or changing tests.

Legend for the modes column: C = client, S = server, H = hydrate; dev/prod = `compileOptions.dev`; L = legacy mode; A = `experimental.async`; `(xfail)` = the test fails against the reference implementation in at least one mode because of a reference defect (see Annex F; listed in `tests/adapters/reference.expected-failures.json`, or reported for listing by the consolidator).

Facets that are not applicable to whole groups of requirements:

- **Compile-time rules** (`state.rune.*`, `state.placement.*`, `state.warn.*`, `state.field.forms` to `state.field.static-same-name`, `state.perf.*`, `state.export.*`, `state.snapshot.anywhere`, `state.eager.anywhere`): runtime modes and dev/prod are n/a (compile kinds run the client compiler only, and the rules do not depend on `dev`); dynamic updates are n/a. Legacy mode is listed where the rule mentions it or where it is the boundary.
- **State proxies** (`state.proxy.*`, `state.array.*` except where a test runs on the server): the server mode is n/a, because `$state` does not create proxies on the server (Annex E); tests that only observe ordinary JavaScript results run on the server too.
- **Development-mode diagnostics** (`state.dev.*`, `state.rune.outside-svelte`): prod is covered by `dev-production-no-warnings` and `dev-equality-production`; the server mode is n/a (the server emits none of them). The `state_snapshot_uncloneable` warning of `state.snapshot.warning*` is not in this group: `$state.snapshot` is shared by the client and the server, so the server emits it too (snapshot-warning runs in all modes).
- **Reactions on the server**: the server has no reactions, so "re-runs"/"updates" facets of runtime requirements are n/a in server mode; the server output of the initial render is still checked whenever a test runs in all modes.
- **experimental.async**: only `state.eager.pending` depends on it; for the other requirements of this chapter it does not change behavior (n/a).


## 01-runes.md

### state.rune.shadowed

- tests: `rune-shadowed-by-parameter` (CSH prod), `rune-shadowed-not-actual-runes` (CSH prod)
- positive: rune-shadowed-by-parameter
- branches: parameter binding (rune-shadowed-by-parameter, rune-shadowed-not-actual-runes), store subscription binding of an imported store named like a rune (rune-shadowed-not-actual-runes)
- modes: C S H prod
- dynamic: rune-shadowed-not-actual-runes (assignment does not update)
- legacy: n/a (no rune references in legacy mode, see state.rune.legacy-store-subscription)

### state.rune.optional-call

- tests: `rune-optional-snapshot` (CSH prod)
- positive: rune-optional-snapshot
- negative: placement-optional-call, placement-optional-call-raw (runes with placement rules)
- modes: C S H

### state.rune.computed-property

- tests: `rune-computed-property` (compile-error), `rune-computed-property-module` (compile-error)
- negative: rune-computed-property (component), rune-computed-property-module (module, other rune)
- boundary: n/a (any computed member is rejected)

### state.rune.renamed-state-frozen

- tests: `rune-renamed-state-frozen` (compile-error), `rune-renamed-state-frozen-module` (compile-error)
- negative: rune-renamed-state-frozen (component), rune-renamed-state-frozen-module (module)

### state.rune.renamed-effect-active

- tests: `rune-renamed-effect-active` (compile-error), `rune-renamed-effect-active-module` (compile-error)
- negative: rune-renamed-effect-active (component), rune-renamed-effect-active-module (module, port of compiler-errors/effect-active-rune)

### state.rune.removed-state-is

- tests: `rune-removed-state-is` (compile-error), `rune-removed-state-is-module` (compile-error)
- negative: rune-removed-state-is, rune-removed-state-is-module

### state.rune.invalid-name

- tests: `rune-invalid-name` (compile-error), `rune-invalid-name-class-field` (compile-error), `rune-invalid-name-effect-module` (compile-error), `rune-invalid-name-module` (compile-error), `rune-invalid-name-nested` (compile-error), `rune-invalid-name-props` (compile-error), `rune-invalid-name-raw-member` (compile-error)
- negative: rune-invalid-name ($state.foo), rune-invalid-name-props ($props.foo), rune-invalid-name-nested, rune-invalid-name-raw-member ($state.raw.foo), rune-invalid-name-module, rune-invalid-name-effect-module, rune-invalid-name-class-field (inside a class field)
- near miss: every valid rune name is accepted by the tests of the other clauses

### state.rune.missing-parentheses

- tests: `rune-missing-parentheses` (compile-error), `rune-missing-parentheses-member` (compile-error), `rune-missing-parentheses-module` (compile-error), `rune-missing-parentheses-new` (compile-error), `rune-missing-parentheses-raw` (compile-error), `rune-missing-parentheses-tagged-template` (compile-error), `rune-missing-parentheses-template` (compile-error), `rune-missing-parentheses-typeof` (compile-error)
- negative: rune-missing-parentheses (variable), rune-missing-parentheses-member, rune-missing-parentheses-raw ($state.raw), rune-missing-parentheses-new, rune-missing-parentheses-typeof, rune-missing-parentheses-tagged-template, rune-missing-parentheses-module, rune-missing-parentheses-template (template expression)

### state.rune.missing-parentheses-argument

- tests: `rune-as-call-argument` (compile-error) (xfail)
- negative: rune-as-call-argument (xfail, reference accepts it)

### state.rune.spread

- tests: `rune-spread-derived` (compile-error), `rune-spread-derived-by` (compile-error), `rune-spread-eager` (compile-error), `rune-spread-inspect-allowed` (compile), `rune-spread-raw` (compile-error), `rune-spread-snapshot` (compile-error), `rune-spread-state` (compile-error), `rune-spread-state-module` (compile-error)
- negative: rune-spread-state, rune-spread-raw, rune-spread-snapshot, rune-spread-eager, rune-spread-derived, rune-spread-derived-by, rune-spread-state-module
- near miss: rune-spread-inspect-allowed ($inspect)

### state.rune.no-arguments

- tests: `rune-no-arguments` (compile-error), `rune-no-arguments-host` (compile-error), `rune-no-arguments-ok` (compile), `rune-no-arguments-props` (compile-error), `rune-no-arguments-props-id` (compile-error)
- negative: rune-no-arguments ($effect.tracking), rune-no-arguments-props ($props), rune-no-arguments-props-id ($props.id), rune-no-arguments-host ($host)
- near miss: rune-no-arguments-ok

### state.rune.arguments-state

- tests: `state-arguments-three-module` (compile-error), `state-arguments-two` (compile-error), `state-arguments-zero-one-ok` (compile), `state-raw-arguments-three-module` (compile-error), `state-raw-arguments-two` (compile-error)
- negative: state-arguments-two, state-raw-arguments-two, state-arguments-three-module, state-raw-arguments-three-module
- near miss (zero and one argument): state-arguments-zero-one-ok, decl-initial-value

### state.rune.arguments-snapshot

- tests: `snapshot-arguments-two` (compile-error), `snapshot-arguments-zero` (compile-error), `snapshot-arguments-zero-declaration` (compile-error)
- negative: snapshot-arguments-zero, snapshot-arguments-zero-declaration, snapshot-arguments-two
- near miss (one argument): snapshot-anywhere, snapshot-anywhere-module

### state.rune.arguments-eager

- tests: `eager-arguments-two` (compile-error), `eager-arguments-zero` (compile-error)
- negative: eager-arguments-zero, eager-arguments-two
- near miss: eager-anywhere, eager-anywhere-module

### state.rune.legacy-store-subscription

- tests: `rune-legacy-store-subscription` (CSH prod legacy), `rune-legacy-store-subscription-options` (CSH prod legacy)
- positive: rune-legacy-store-subscription (compile option), rune-legacy-store-subscription-options (svelte:options, $state and $state.raw)
- modes: C S H prod L

### state.rune.invalid-usage

- tests: `rune-invalid-usage-compile-option-legacy` (compile-error), `rune-invalid-usage-derived` (compile-error), `rune-invalid-usage-module-script` (compile-error), `rune-invalid-usage-props` (compile-error)
- negative: rune-invalid-usage-module-script ($state), rune-invalid-usage-derived ($derived), rune-invalid-usage-props ($props), rune-invalid-usage-compile-option-legacy (made legacy by the compile option runes: false, no svelte:options)
- near miss: rune-invalid-usage-instance-ok

### state.rune.invalid-usage-instance

- tests: `rune-invalid-usage-instance-compile-option-ok` (compile), `rune-invalid-usage-instance-ok` (compile)
- positive: rune-invalid-usage-instance-ok (made legacy by svelte:options), rune-invalid-usage-instance-compile-option-ok (made legacy by the compile option runes: false), rune-legacy-store-subscription (runtime)

### state.rune.outside-svelte

- tests: `rune-outside-svelte` (C dev, error), `rune-outside-svelte-assigned-ok` (C dev), `rune-outside-svelte-bindable` (C dev, error), `rune-outside-svelte-derived` (C dev, error), `rune-outside-svelte-effect` (C dev, error), `rune-outside-svelte-inspect` (C dev, error), `rune-outside-svelte-props` (C dev, error)
- branches (each global): rune-outside-svelte ($state), rune-outside-svelte-derived, rune-outside-svelte-effect, rune-outside-svelte-inspect, rune-outside-svelte-props, rune-outside-svelte-bindable
- negative (assigned global): rune-outside-svelte-assigned-ok
- modes: client dev only; server and prod: n/a (ordinary ReferenceError, specified by NOTE only); hydrate: n/a (same runtime path as client)

## 02-state-declarations.md

### state.placement.valid

- tests: `decl-in-event-handler` (CSH prod), `passing-closure-getter` (CSH prod), `placement-for-init-dev` (CSH dev) (xfail), `placement-for-init-ok` (CSH prod) (xfail), `placement-valid-declarations` (compile), `placement-valid-module` (compile), `placement-valid-static-block` (CSH prod), `placement-valid-typescript` (compile)
- positive: placement-valid-declarations (let/const/var, destructuring, nested function, block), placement-valid-module, placement-valid-static-block (runtime), placement-valid-typescript; for statement initializer: placement-for-init-ok (runtime, prod), placement-for-init-dev (runtime, dev); both xfail in C and H (the reference accepts the declaration but compiles the reads and writes of the loop variable as plain variable accesses, see the NOTE after InitializeStateVariable in spec/04-state/02-state-declarations.md), pass in S
- interactions: decl-in-event-handler (declaration in an event handler), passing-closure-getter, passing-define-property-accessor (in a loop body), unsafe-mutation-local-function (in a function called from a derived)

### state.placement.invalid

- tests: `placement-array-element` (compile-error), `placement-arrow-body` (compile-error), `placement-attribute` (compile-error), `placement-call-argument` (compile-error), `placement-call-argument-module` (compile-error), `placement-conditional` (compile-error), `placement-default-parameter` (compile-error), `placement-expression-statement` (compile-error), `placement-member-of-call` (compile-error), `placement-module-expression-statement` (compile-error), `placement-object-property` (compile-error), `placement-raw-call-argument` (compile-error), `placement-return` (compile-error), `placement-template-expression` (compile-error), `placement-variable-assignment` (compile-error)
- negative (one per example of the requirement): placement-expression-statement, placement-module-expression-statement, placement-call-argument, placement-call-argument-module, placement-raw-call-argument, placement-conditional, placement-object-property, placement-variable-assignment, placement-default-parameter, placement-array-element, placement-template-expression, placement-attribute, placement-member-of-call, placement-return, placement-arrow-body

### state.placement.const-tag

- tests: `placement-const-tag` (compile-error), `placement-const-tag-raw` (compile-error)
- negative: placement-const-tag ($state), placement-const-tag-raw ($state.raw, in a snippet)

### state.placement.optional-call

- tests: `placement-optional-call` (compile-error), `placement-optional-call-raw` (compile-error), `rune-optional-snapshot` (CSH prod)
- negative: placement-optional-call ($state), placement-optional-call-raw ($state.raw)
- positive (rune without placement rules): rune-optional-snapshot

### state.placement.constructor-return

- tests: `placement-constructor-return` (compile-error) (xfail), `placement-constructor-sequence` (compile-error)
- negative: placement-constructor-return (xfail), placement-constructor-sequence

### state.variable.reassigned-export-specifier

- tests: `warn-non-reactive-update-export-specifier` (compile-warning), `warn-referenced-locally-export-specifier` (compile-warning)
- branches: warn-non-reactive-update-export-specifier (non_reactive_update), warn-referenced-locally-export-specifier (state_referenced_locally)
- boundary (reference before the specifier): implementation-defined (Annex E)

### state.warn.referenced-locally

- tests: `warn-referenced-locally-compound-assignment-ok` (compile), `warn-referenced-locally-console` (compile-warning), `warn-referenced-locally-derived-argument` (compile-warning), `warn-referenced-locally-export-specifier` (compile-warning), `warn-referenced-locally-function` (compile-warning), `warn-referenced-locally-initializer` (compile-warning), `warn-referenced-locally-module` (compile-warning), `warn-referenced-locally-primitive` (compile-warning), `warn-referenced-locally-raw` (compile-warning), `warn-referenced-locally-reassigned` (compile-warning), `warn-referenced-locally-same-function` (compile-warning), `warn-referenced-locally-statically-primitive` (compile-warning), `warn-referenced-locally-template-literal` (compile-warning), `warn-referenced-locally-types-ok` (compile), `warn-referenced-locally-unary` (compile-warning), `warn-referenced-locally-undefined` (compile-warning), `warn-referenced-locally-write-only-ok` (compile)
- positive: warn-referenced-locally-primitive, -console, -initializer, -statically-primitive, -raw, -reassigned, -same-function, -module, warn-referenced-locally-derived-argument ($state argument warns, $derived argument does not)
- IsStaticallyNonProxyable branches that warn: Literal (warn-referenced-locally-primitive), BinaryExpression and Identifier bound to a literal (warn-referenced-locally-statically-primitive), TemplateLiteral (warn-referenced-locally-template-literal), ArrowFunctionExpression and FunctionExpression (warn-referenced-locally-function), UnaryExpression (warn-referenced-locally-unary), the identifier undefined (warn-referenced-locally-undefined)
- negative: warn-referenced-locally-write-only-ok, warn-referenced-locally-compound-assignment-ok (left operand of +=, operand of ++), warn-referenced-locally-types-ok (type annotations)
- legacy: n/a (runes-only rule)

### state.warn.referenced-locally-closure

- tests: `warn-referenced-locally-closure-ok` (compile), `warn-referenced-locally-derived-argument` (compile-warning)
- negative: warn-referenced-locally-closure-ok, warn-referenced-locally-derived-argument

### state.warn.referenced-locally-object

- tests: `warn-referenced-locally-identifier-function-ok` (compile), `warn-referenced-locally-identifier-object-ok` (compile), `warn-referenced-locally-identifier-reassigned-ok` (compile), `warn-referenced-locally-object-ok` (compile)
- negative: warn-referenced-locally-object-ok, IsStaticallyNonProxyable step 4 branches that do not warn: warn-referenced-locally-identifier-reassigned-ok (binding reassigned), warn-referenced-locally-identifier-function-ok (function declaration), warn-referenced-locally-identifier-object-ok (bound to an object literal)

### state.warn.referenced-locally-inspect

- tests: `warn-referenced-locally-inspect` (compile)
- negative: warn-referenced-locally-inspect

### state.warn.non-reactive-update

- tests: `warn-non-reactive-update` (compile-warning), `warn-non-reactive-update-export-specifier` (compile-warning), `warn-non-reactive-update-ignored` (compile), `warn-non-reactive-update-legacy-ok` (compile), `warn-non-reactive-update-module-script` (compile-warning), `warn-non-reactive-update-nested-ok` (compile), `warn-non-reactive-update-once` (compile-warning), `warn-non-reactive-update-proxy-mutation-ok` (compile), `warn-non-reactive-update-several` (compile-warning), `warn-non-reactive-update-state-ok` (compile), `warn-non-reactive-update-var` (compile-warning)
- positive: warn-non-reactive-update, warn-non-reactive-update-module-script, warn-non-reactive-update-several (two variables), warn-non-reactive-update-export-specifier, warn-non-reactive-update-var (var declaration)
- boundary: warn-non-reactive-update-once (once per variable)
- negative: warn-non-reactive-update-state-ok, warn-non-reactive-update-proxy-mutation-ok, warn-non-reactive-update-nested-ok, warn-non-reactive-update-ignored (svelte-ignore), warn-non-reactive-update-legacy-ok (legacy mode)

### state.warn.non-reactive-update-bind-this

- tests: `warn-non-reactive-update-bind-this-await` (compile-warning), `warn-non-reactive-update-bind-this-each` (compile-warning), `warn-non-reactive-update-bind-this-in-block` (compile-warning), `warn-non-reactive-update-bind-this-key` (compile-warning), `warn-non-reactive-update-bind-this-mixed` (compile-warning), `warn-non-reactive-update-bind-this-ok` (compile)
- branches: warn-non-reactive-update-bind-this-in-block (if), warn-non-reactive-update-bind-this-each, warn-non-reactive-update-bind-this-await, warn-non-reactive-update-bind-this-key
- negative: warn-non-reactive-update-bind-this-ok, warn-non-reactive-update-bind-this-mixed (state variable and top-level binding do not warn)

### state.warn.non-reactive-update-handler

- tests: `warn-non-reactive-update-handler-ok` (compile), `warn-non-reactive-update-several` (compile-warning)
- negative: warn-non-reactive-update-handler-ok, warn-non-reactive-update-several (d)

### state.decl.initial-value

- tests: `decl-initial-value` (CSH prod), `decl-initial-value-edge` (CSH prod)
- positive: decl-initial-value
- boundary: decl-initial-value-edge (null, NaN, 0, '', large bigint, non-ASCII, symbol), decl-initial-value (no argument)
- modes: C S H prod
- dev: n/a (no dev-specific behavior)

### state.decl.read

- tests: `decl-initial-value` (CSH prod), `decl-reactive-update` (CSH prod), `decl-read-in-blocks` (CSH prod), `decl-var-hoisting` (CSH prod), `placement-for-init-dev` (CSH dev) (xfail), `placement-for-init-ok` (CSH prod) (xfail), `raw-independent-sources` (CSH prod)
- positive: decl-reactive-update, decl-initial-value
- interactions: decl-read-in-blocks (if, each, key, snippet, component prop, svelte:element attribute)
- dynamic: decl-read-in-blocks (removal and re-creation of a branch)
- boundary: decl-var-hoisting; for statement initializer: placement-for-init-ok, placement-for-init-dev (xfail in C and H)
- negative (unrelated source): raw-independent-sources

### state.decl.var-hoisting

- tests: `decl-var-hoisting` (CSH prod)
- positive: decl-var-hoisting

### state.decl.write

- tests: `decl-assignment-value` (C prod), `decl-initial-value-edge` (CSH prod), `decl-logical-assignment` (CSH prod), `decl-reactive-update` (CSH prod), `decl-read-in-blocks` (CSH prod), `decl-reassign-copied-target` (CSH dev), `decl-var-hoisting` (CSH prod), `placement-for-init-dev` (CSH dev) (xfail), `placement-for-init-ok` (CSH prod) (xfail), `proxy-bigint-increment` (CSH prod), `raw-independent-sources` (CSH prod)
- positive: decl-reactive-update, decl-initial-value-edge
- branches ($state proxies, raw stores as is): decl-assignment-value, raw-no-proxy, decl-reassign-copied-target (copied and frozen objects)
- interactions: decl-read-in-blocks
- boundary: for statement update `i++`: placement-for-init-ok, placement-for-init-dev (xfail in C and H)
- modes: C S H prod, dev (decl-reassign-copied-target)

### state.decl.logical-assignment

- tests: `decl-assignment-value-nullish-push` (CSH prod), `decl-logical-assignment` (CSH prod), `decl-logical-assignment-right-operand` (CSH prod), `unsafe-mutation-logical-short-circuit` (C prod, error)
- positive: decl-logical-assignment, decl-assignment-value-nullish-push
- right operand evaluated only when ECMAScript would: decl-logical-assignment-right-operand (side-effecting right operand: 0 evaluations when short-circuiting, 1 otherwise, for ||=, &&= and ??=)
- negative/error: unsafe-mutation-logical-short-circuit (short-circuit still checks)

### state.decl.destructuring-assignment

- tests: `decl-destructuring-assignment` (C prod)
- positive: decl-destructuring-assignment
- server: n/a (no proxies, ordinary assignment)

### state.decl.for-head

- tests: `assign-for-of-head` (CSH prod) (xfail)
- positive: assign-for-of-head (xfail on client)

### state.decl.assignment-value

- tests: `decl-assignment-value` (C prod), `decl-assignment-value-nullish-push` (CSH prod), `decl-logical-assignment` (CSH prod)
- positive: decl-assignment-value, decl-logical-assignment, decl-assignment-value-nullish-push (port of proxy-coercive-assignment)

### state.decl.compound

- tests: `decl-compound` (CS prod)
- positive: decl-compound (++/--, +=, *=, bigint, string)
- boundary: proxy-bigint-increment (bigint property)

### state.decl.destructuring

- tests: `decl-destructuring` (CSH prod)
- positive: decl-destructuring

### state.decl.const

- tests: `decl-const-mutation` (CSH prod), `decl-const-reassignment` (compile-error), `decl-const-update` (compile-error)
- positive: decl-const-mutation
- negative: decl-const-reassignment (=), decl-const-update (++)

### state.equality.strict

- tests: `equality-strict` (C prod), `proxy-delete-json` (CSH prod), `raw-self-reassign` (CSH prod)
- positive: equality-strict (NaN, -0, same proxy, equal primitive)
- dynamic: raw-self-reassign, proxy-delete-json (setting an equal property value)
- server: n/a (no reactions)

### state.raw.no-proxy

- tests: `raw-keyed-each-new-item` (CSH prod), `raw-no-proxy` (CS prod)
- positive: raw-no-proxy
- interactions: raw-keyed-each-new-item (keyed each keeps raw items)

### state.raw.mutation-not-reactive

- tests: `raw-mutation-not-reactive` (CSH prod), `raw-self-reassign` (CSH prod)
- positive: raw-mutation-not-reactive, raw-self-reassign

### state.raw.contains-proxy

- tests: `decl-in-event-handler` (CSH prod), `raw-contains-proxy` (CSH prod)
- positive: raw-contains-proxy, decl-in-event-handler

### state.unsafe-mutation.derived

- tests: `field-logical-assignment-in-derived-throws` (C prod, error), `unsafe-mutation-derived` (C prod, error), `unsafe-mutation-derived-dev` (C dev, error), `unsafe-mutation-legacy-loaded` (C prod legacy, error) (xfail), `unsafe-mutation-raw-derived` (C prod, error)
- positive (error): unsafe-mutation-derived (prod), unsafe-mutation-derived-dev (dev), unsafe-mutation-raw-derived ($state.raw), field-logical-assignment-in-derived-throws (state field)
- negative: unsafe-mutation-local-ok, unsafe-mutation-untrack, unsafe-mutation-effect-ok
- server: n/a (no reactions)

### state.unsafe-mutation.proxy

- tests: `unsafe-mutation-proxy` (C prod, error), `unsafe-mutation-proxy-delete` (C prod, error)
- branches: unsafe-mutation-proxy (assign), unsafe-mutation-proxy-delete (delete)

### state.unsafe-mutation.template

- tests: `unsafe-mutation-each-expression` (C prod, error), `unsafe-mutation-template` (C prod, error), `unsafe-mutation-template-expression` (C prod, error)
- branches: unsafe-mutation-template (if condition), unsafe-mutation-template-expression (expression tag), unsafe-mutation-each-expression (each expression)

### state.unsafe-mutation.local

- tests: `unsafe-mutation-local-function` (CSH prod), `unsafe-mutation-local-ok` (CSH prod)
- positive: unsafe-mutation-local-ok, unsafe-mutation-local-function (state created in a function called by the derived, written later by an effect)

### state.unsafe-mutation.effect-ok

- tests: `unsafe-mutation-effect-ok` (CSH prod), `unsafe-mutation-local-function` (CSH prod), `unsafe-mutation-outside-reaction-ok` (CSH prod)
- positive: unsafe-mutation-effect-ok ($effect, $effect.pre, handler), unsafe-mutation-local-function, unsafe-mutation-outside-reaction-ok (outside every reaction: a microtask callback and an exported function called by the test, while a derived exists)

### state.unsafe-mutation.untrack

- tests: `unsafe-mutation-untrack` (C prod)
- positive: unsafe-mutation-untrack

### state.unsafe-mutation.eager

- tests: `unsafe-mutation-eager` (C prod, error), `unsafe-mutation-eager-untrack` (C prod, error), `unsafe-mutation-inspect-with` (C dev, error)
- branches: unsafe-mutation-eager ($state.eager), unsafe-mutation-eager-untrack (write inside an explicit untrack in the argument of $state.eager, the difference from state.unsafe-mutation.untrack), unsafe-mutation-inspect-with ($inspect().with, dev; untracked by the runtime itself)

### state.unsafe-mutation.mode

- tests: `unsafe-mutation-legacy-loaded` (C prod legacy, error) (xfail)
- positive: unsafe-mutation-legacy-loaded (xfail)

### state.server.value

- tests: `decl-initial-value` (CSH prod), `decl-initial-value-edge` (CSH prod), `server-mutation-before-render` (S prod)
- positive: decl-initial-value, server-mutation-before-render
- boundary: decl-initial-value-edge (server mode)

### state.server.mutation-before-render

- tests: `server-mutation-before-render` (S prod)
- positive: server-mutation-before-render

## 03-state-proxies.md

### state.proxy.idempotent-wrapper

- tests: `proxy-idempotent-wrapper` (C prod)
- positive: proxy-idempotent-wrapper

### state.proxy.proxyable

- tests: `decl-in-event-handler` (CSH prod), `decl-reassign-copied-target` (CSH dev), `proxy-proxyable` (C prod)
- positive: proxy-proxyable (object, array, JSON.parse, frozen)
- interactions: decl-in-event-handler, decl-reassign-copied-target

### state.proxy.non-proxyable

- tests: `proxy-non-proxyable` (CS prod)
- positive: proxy-non-proxyable (primitives, null, class instance, Object.create, Date, Map, Set, function, DOM node)

### state.proxy.component-exports

- tests: `proxy-component-exports` (C prod)
- positive: proxy-component-exports

### state.proxy.idempotent

- tests: `proxy-idempotent` (C prod)
- positive: proxy-idempotent

### state.proxy.distinct

- tests: `proxy-distinct` (CSH prod)
- positive: proxy-distinct

### state.proxy.target-unchanged

- tests: `decl-reassign-copied-target` (CSH dev), `proxy-target-unchanged` (C prod)
- positive: proxy-target-unchanged, decl-reassign-copied-target

### state.proxy.identity

- tests: `proxy-proxyable` (C prod)
- positive: proxy-proxyable

### state.proxy.get-deep

- tests: `module-script-nested-export` (CSH prod), `proxy-deep-each-bind` (CSH prod), `proxy-get-deep` (C prod)
- positive: proxy-get-deep
- interactions: proxy-deep-each-bind (bind:checked in each), module-script-nested-export

### state.proxy.get-tracking

- tests: `proxy-get-tracking` (CSH prod)
- positive: proxy-get-tracking

### state.proxy.get-missing

- tests: `proxy-get-missing` (CSH prod), `proxy-symbol-unicode-keys` (C prod)
- positive: proxy-get-missing
- boundary: proxy-symbol-unicode-keys (symbol and non-ASCII keys)

### state.proxy.get-accessor

- tests: `proxy-get-accessor` (CSH prod), `proxy-set-accessor-bind` (CSH prod)
- positive: proxy-get-accessor, proxy-set-accessor-bind

### state.proxy.set-deep

- tests: `proxy-set-deep` (CSH prod)
- positive: proxy-set-deep

### state.proxy.set-notify

- tests: `proxy-bigint-increment` (CSH prod), `proxy-deep-each-bind` (CSH prod), `proxy-get-tracking` (CSH prod), `proxy-set-notify-keys` (CSH prod), `proxy-symbol-unicode-keys` (C prod)
- positive: proxy-get-tracking, proxy-set-notify-keys
- boundary: proxy-symbol-unicode-keys, proxy-bigint-increment
- interactions: proxy-deep-each-bind

### state.proxy.set-accessor

- tests: `proxy-get-accessor` (CSH prod), `proxy-set-accessor-bind` (CSH prod)
- positive: proxy-get-accessor
- interactions: proxy-set-accessor-bind (bind:value, all modes)

### state.proxy.set-non-writable

- tests: `proxy-set-non-writable` (C prod), `proxy-set-non-writable-same-value` (C prod)
- branches: proxy-set-non-writable (different value throws), proxy-set-non-writable-same-value (same value)

### state.proxy.set-assignment-value

- tests: `proxy-set-assignment-value` (C prod)
- positive: proxy-set-assignment-value

### state.proxy.set-inherited-key

- tests: `proxy-set-inherited-key` (C prod) (xfail)
- positive: proxy-set-inherited-key (xfail)

### state.proxy.has

- tests: `proxy-has-tracking` (CH prod), `proxy-has-untracked` (CS prod), `proxy-set-notify-keys` (CSH prod)
- positive: proxy-has-tracking, proxy-set-notify-keys
- negative (no reaction): proxy-has-untracked (C and S)

### state.proxy.descriptor

- tests: `proxy-descriptor` (C prod)
- positive: proxy-descriptor

### state.proxy.define-fixed

- tests: `proxy-define-absent-fields` (C prod), `proxy-define-accessor-throws` (C prod, error), `proxy-define-non-enumerable-throws` (C prod, error), `proxy-freeze-throws` (C prod, error)
- branches: proxy-define-accessor-throws, proxy-define-non-enumerable-throws, proxy-freeze-throws
- boundary (absent fields): proxy-define-absent-fields

### state.proxy.define-value

- tests: `proxy-define-property-array-length` (C prod), `proxy-define-property-array-length-removes` (C prod) (xfail), `proxy-define-property-as-set` (C prod) (xfail), `proxy-define-property-existing-key` (C prod), `proxy-define-property-replaces-accessor` (C prod)
- positive: proxy-define-property-existing-key (key with a source: proxied value, readers re-run; step 7)
- branches: proxy-define-property-replaces-accessor (accessor of the target replaced without calling the setter), proxy-define-property-array-length (step 2: array length, readers of the length re-run), proxy-define-property-array-length-removes (step 2: removed indices absent; xfail), proxy-define-property-as-set (new key: proxied, key readers re-run; xfail)
- negative/error: see state.proxy.define-fixed

### state.proxy.delete

- tests: `array-delete-element` (CSH prod), `proxy-add-delete-in-effect` (CSH prod), `proxy-delete` (CSH prod), `proxy-delete-json` (CSH prod), `proxy-delete-missing` (C prod), `proxy-delete-read-missing` (C prod), `proxy-keys-derived-delete` (CSH prod), `proxy-symbol-unicode-keys` (C prod)
- positive: proxy-delete, proxy-keys-derived-delete, proxy-delete-json
- boundary: proxy-delete-missing (absent key never read: step 3, no re-run), proxy-delete-read-missing (absent key read before, so it has a source: step 4, key readers re-run), array-delete-element (array hole), proxy-symbol-unicode-keys (symbol key)
- dynamic: proxy-keys-derived-delete and proxy-delete-json (re-adding), proxy-add-delete-in-effect (child teardown)

### state.proxy.delete-non-configurable

- tests: `proxy-delete-non-configurable` (C prod)
- positive: proxy-delete-non-configurable

### state.proxy.ownkeys

- tests: `proxy-add-delete-in-effect` (CSH prod), `proxy-delete-json` (CSH prod), `proxy-keys-derived-delete` (CSH prod), `proxy-set-notify-keys` (CSH prod), `proxy-symbol-unicode-keys` (C prod)
- positive: proxy-set-notify-keys
- interactions: proxy-keys-derived-delete (derived + each), proxy-delete-json (JSON.stringify), proxy-add-delete-in-effect
- boundary: proxy-symbol-unicode-keys (Reflect.ownKeys with a symbol)

### state.proxy.ownkeys-order

- tests: `proxy-delete-json` (CSH prod), `proxy-ownkeys-order` (C prod)
- positive: proxy-ownkeys-order, proxy-delete-json (a deleted key of the target that is re-added keeps its position among the target's keys: a,b,c, unlike an ordinary object)

### state.proxy.prototype-fixed

- tests: `proxy-prototype-fixed` (C prod, error), `proxy-prototype-fixed-array` (C prod, error), `proxy-prototype-fixed-reflect` (C prod, error)
- branches: proxy-prototype-fixed (Object.setPrototypeOf), proxy-prototype-fixed-reflect (Reflect.setPrototypeOf), proxy-prototype-fixed-array (array proxy, null)

### state.proxy.prototype

- tests: `proxy-prototype` (CS prod)
- positive: proxy-prototype

### state.array.length

- tests: `array-bind-this-elements` (CH prod), `array-length` (CSH prod), `array-length-zero` (CSH prod)
- positive: array-length
- boundary: array-length-zero
- interactions: array-bind-this-elements (bind:this into indices, C and H)

### state.array.truncate

- tests: `array-length-zero` (CSH prod), `array-truncate` (CSH prod), `proxy-define-property-array-length` (C prod), `proxy-define-property-array-length-removes` (C prod) (xfail)
- positive: array-truncate
- interactions: proxy-define-property-array-length (by Object.defineProperty), proxy-define-property-array-length-removes (xfail)
- boundary: array-length-zero (to 0, then push)

### state.array.length-coercion

- tests: `array-length-negative-throws` (CS prod) (xfail), `array-length-string` (C prod) (xfail)
- branches: array-length-string ('0', 1.5; xfail), array-length-negative-throws (-1 and NaN; xfail on the client, passes on the server)

### state.array.methods

- tests: `array-methods-contents` (CS prod), `array-methods-reactive` (CSH prod), `array-sort-in-effect` (CSH prod), `passing-proxy-prop-push` (CSH prod)
- positive: array-methods-contents (every method, C and S), array-methods-reactive
- boundary, an element assigned -0 over 0 keeps its value: array-methods-equal-value
- interactions: array-sort-in-effect, passing-proxy-prop-push

### state.array.non-mutating

- tests: `array-delete-element` (CSH prod), `array-non-mutating` (CSH prod), `array-template-tostring` (CSH prod)
- positive: array-non-mutating
- boundary: array-template-tostring (implicit join), array-delete-element

### state.array.elements-proxied

- tests: `array-elements-proxied` (CSH prod)
- positive: array-elements-proxied

### state.proxy.cycle

- tests: `proxy-cycle` (CSH prod)
- positive: proxy-cycle

### state.proxy.shared-initial

- tests: `proxy-shared-initial` (C prod)
- positive: proxy-shared-initial

## 04-state-fields.md

### state.field.forms

- tests: `field-forms` (C prod), `field-forms-compile` (compile), `field-public-and-private-same-name` (CSH prod), `field-string-literal-toggle` (CSH prod)
- positive: field-forms (runtime), field-forms-compile, field-string-literal-toggle (string key, attribute), field-public-and-private-same-name

### state.field.constructor-position

- tests: `field-subclass` (CSH prod)
- positive: field-subclass (after super())

### state.field.invalid-static

- tests: `field-invalid-static` (compile-error), `field-invalid-static-raw` (compile-error)
- negative: field-invalid-static, field-invalid-static-raw

### state.field.invalid-computed

- tests: `field-invalid-computed` (compile-error), `field-invalid-computed-constructor` (compile-error), `field-invalid-computed-identifier-constructor` (compile-error)
- negative: field-invalid-computed, field-invalid-computed-constructor, field-invalid-computed-identifier-constructor

### state.field.invalid-nested

- tests: `field-invalid-arrow-field` (compile-error), `field-invalid-method` (compile-error), `field-invalid-nested-block` (compile-error), `field-invalid-nested-function` (compile-error)
- negative: field-invalid-nested-block, field-invalid-nested-function, field-invalid-method, field-invalid-arrow-field

### state.field.invalid-operator

- tests: `field-invalid-chained` (compile-error), `field-invalid-compound` (compile-error), `field-invalid-other-object` (compile-error)
- negative: field-invalid-compound, field-invalid-other-object, field-invalid-chained

### state.field.duplicate

- tests: `field-duplicate-body` (compile-error), `field-duplicate-body-constructor` (compile-error), `field-duplicate-constructor` (compile-error), `field-duplicate-constructor-intervening` (compile-error), `field-duplicate-identifier-literal` (compile-error), `field-duplicate-literal-body-constructor` (compile-error), `field-duplicate-private` (compile-error)
- negative: field-duplicate-body, field-duplicate-constructor, field-duplicate-body-constructor, field-duplicate-private, field-duplicate-literal-body-constructor, field-duplicate-identifier-literal, field-duplicate-constructor-intervening

### state.field.invalid-assignment

- tests: `field-invalid-assignment-before` (compile-error), `field-invalid-assignment-in-block` (compile-error), `field-invalid-assignment-literal-key` (compile-error), `field-invalid-assignment-private` (compile-error), `field-invalid-assignment-update` (compile-error), `field-read-before-declaration-ok` (compile)
- negative: field-invalid-assignment-before, -update, -private, -literal-key, -in-block
- near miss: field-read-before-declaration-ok

### state.field.invalid-assignment-field

- tests: `field-computed-field-no-initializer-ok` (compile), `field-invalid-assignment-computed-field` (compile-error), `field-invalid-assignment-computed-field-constructor` (compile-error)
- negative: field-invalid-assignment-computed-field, field-invalid-assignment-computed-field-constructor
- near miss: field-computed-field-no-initializer-ok

### state.field.invalid-assignment-field-after

- tests: `field-computed-field-after-ok` (compile), `field-computed-literal-after-kept` (CSH prod) (xfail)
- positive: field-computed-field-after-ok, field-computed-literal-after-kept (xfail on C/H)

### state.field.invalid-assignment-field-identifier-key

- tests: `field-computed-identifier-key-ok` (compile) (xfail)
- positive: field-computed-identifier-key-ok (xfail)

### state.field.assignment-in-nested-function

- tests: `field-assignment-nested-function-ok` (compile)
- positive: field-assignment-nested-function-ok

### state.field.duplicate-member

- tests: `field-duplicate-member-getter` (compile-error), `field-duplicate-member-initialized-field` (compile-error), `field-duplicate-member-method` (compile-error), `field-duplicate-member-method-constructor` (compile-error), `field-duplicate-member-static-method-ignored` (compile-error)
- negative: field-duplicate-member-method, -getter, -initialized-field, -method-constructor, field-duplicate-member-static-method-ignored

### state.field.duplicate-member-plain

- tests: `field-duplicate-field-getter` (compile-error), `field-duplicate-field-method` (compile-error), `field-duplicate-getters` (compile-error), `field-duplicate-legacy-ok` (compile), `field-duplicate-method-then-getter` (compile-error), `field-duplicate-methods` (compile-error), `field-duplicate-plain-fields` (compile-error), `field-duplicate-setter-field` (compile-error), `field-duplicate-static-methods` (compile-error)
- negative (one per branch): field-duplicate-plain-fields, field-duplicate-methods, field-duplicate-static-methods, field-duplicate-getters, field-duplicate-field-method, field-duplicate-field-getter, field-duplicate-setter-field, field-duplicate-method-then-getter
- legacy: field-duplicate-legacy-ok (runes-only check)

### state.field.duplicate-member-order

- tests: `field-getter-then-method-ok` (compile)
- positive: field-getter-then-method-ok

### state.field.duplicate-member-static-fields

- tests: `field-duplicate-static-fields-ok` (compile)
- positive: field-duplicate-static-fields-ok

### state.field.duplicate-member-accessor-pair

- tests: `field-accessor-pair-ok` (compile)
- positive: field-accessor-pair-ok

### state.field.predeclared

- tests: `field-predeclared` (CSH prod)
- positive: field-predeclared

### state.field.static-same-name

- tests: `field-static-after-kept` (CSH prod) (xfail), `field-static-same-name` (compile) (xfail)
- positive: field-static-same-name (xfail), field-static-after-kept (xfail on C/H)

### state.perf.inline-class

- tests: `perf-inline-class` (compile-warning), `perf-inline-class-module-function` (compile-warning), `perf-inline-class-module-script-ok` (compile), `perf-inline-class-module-top-ok` (compile), `perf-inline-class-named-in-function` (compile-warning), `perf-inline-class-template` (compile-warning), `perf-nested-class-used-in-function-ok` (compile)
- positive: perf-inline-class (instance top level), perf-inline-class-module-function, perf-inline-class-named-in-function, perf-inline-class-template
- negative: perf-inline-class-module-top-ok, perf-inline-class-module-script-ok, perf-nested-class-used-in-function-ok

### state.perf.nested-class

- tests: `perf-nested-class` (compile-warning), `perf-nested-class-expression-ok` (compile), `perf-nested-class-legacy` (compile-warning), `perf-nested-class-module-deep` (compile-warning), `perf-nested-class-module-ok` (compile), `perf-nested-class-module-script` (compile-warning), `perf-nested-class-static-block` (compile-warning), `perf-nested-class-static-block-ok` (compile), `perf-nested-class-used-in-function-ok` (compile)
- positive: perf-nested-class, perf-nested-class-module-deep, perf-nested-class-module-script, perf-nested-class-legacy (legacy mode)
- negative: perf-nested-class-module-ok, perf-nested-class-used-in-function-ok, perf-nested-class-expression-ok (class expression at function depth 2 in the instance script)
- class static block counts for the depth: perf-nested-class-static-block (depth 2, warns), perf-nested-class-static-block-ok (depth 1, no warning)

### state.field.accessor

- tests: `field-accessor` (C prod)
- positive: field-accessor
- server: implementation-defined (Annex E)

### state.field.reactive

- tests: `field-effect-in-constructor` (CSH prod), `field-forms` (C prod), `field-name-collision-private-method` (CSH prod), `field-name-collision-private-plain` (CSH prod), `field-per-instance` (CSH prod), `field-private-raw-accessors` (CSH prod), `field-read-in-constructor` (CSH prod), `field-string-literal-toggle` (CSH prod)
- positive: field-forms, field-per-instance
- branches: field-private-raw-accessors (private raw via user setter), field-effect-in-constructor (effect in constructor), field-read-in-constructor (read before reassignment), field-name-collision-private-plain, field-name-collision-private-method (user private method with the name of the public state field; port of runtime-runes/class-disabinguate-private-method-definition), field-string-literal-toggle
- modes: C S H in the component tests

### state.field.proxy

- tests: `field-private-logical-assignment-constructor` (CSH prod), `field-proxy` (C prod)
- positive: field-proxy, field-private-logical-assignment-constructor

### state.field.logical-assignment

- tests: `field-assignment-value` (CSH prod), `field-logical-assignment-in-derived-throws` (C prod, error), `field-logical-assignment-right-operand` (CSH prod), `field-logical-assignment-short-circuit` (CSH prod), `field-private-logical-assignment-constructor` (CSH prod)
- branches: field-logical-assignment-short-circuit (||=, &&=, ??= short-circuit; private and public), field-logical-assignment-in-derived-throws (no short-circuit writes), field-private-logical-assignment-constructor (stored values are proxied)
- right operand evaluated only when ECMAScript would: field-logical-assignment-right-operand (private and public fields, side-effecting right operand)
- value of the expression: field-assignment-value (see state.field.assignment-value)

### state.field.assignment-value

- tests: `field-assignment-value` (CSH prod)
- positive: field-assignment-value (private =, ||=, &&=, ??= evaluate to the stored value: the proxy on the client; public ||= evaluates to the right operand)
- modes: C S H (the server stores the object itself, so the comparisons with the stored value hold there too; the proxy/object distinction is checked in C and H by test())
- dynamic: n/a (the value of an expression)

### state.field.private-receiver

- tests: `field-name-collision-private-method` (CSH prod), `field-name-collision-private-plain` (CSH prod), `field-private-local-receiver` (CSH prod), `field-private-other-receiver` (CSH prod), `field-public-and-private-same-name` (CSH prod)
- positive: field-private-other-receiver, field-private-local-receiver
- boundary: field-public-and-private-same-name, field-name-collision-private-plain, field-name-collision-private-method
- another instance in a constructor (xfail): field-private-other-instance-constructor

### state.field.per-instance

- tests: `field-per-instance` (CSH prod)
- positive: field-per-instance

### state.field.subclass

- tests: `field-subclass` (CSH prod)
- positive: field-subclass

### state.field.this-binding

- tests: `field-this-binding` (CSH prod)
- positive: field-this-binding (arrow field keeps the instance; a method passed without its receiver, onclick={todo.check}, is called with another this; todo.clear() is called with the instance)

### state.field.server

- tests: `field-server` (S prod)
- positive: field-server
- modes: S (the component field tests also render on the server)

## 05-state-snapshot.md

### state.snapshot.anywhere

- tests: `snapshot-anywhere` (compile), `snapshot-anywhere-module` (compile)
- positive: snapshot-anywhere, snapshot-anywhere-module, rune-optional-snapshot

### state.snapshot.copy

- tests: `snapshot-copy` (CS prod)
- positive: snapshot-copy

### state.snapshot.plain-objects

- tests: `snapshot-plain-objects` (CS prod)
- positive: snapshot-plain-objects

### state.snapshot.array-holes

- tests: `snapshot-array-holes` (CS prod)
- positive: snapshot-array-holes

### state.snapshot.cycles

- tests: `snapshot-cycles` (CS prod)
- positive: snapshot-cycles
- objects reached twice, copied once or each time: snapshot-cycles-copied-anew

### state.snapshot.map-set

- tests: `snapshot-map-set` (C prod)
- positive: snapshot-map-set

### state.snapshot.map-set-detection

- tests: `snapshot-map-subclass-object` (CS prod)
- positive: snapshot-map-subclass-object

### state.snapshot.date

- tests: `snapshot-date` (CS prod), `snapshot-svelte-date` (CSH prod)
- positive: snapshot-date
- boundary: snapshot-svelte-date (Date subclass, reactive)
- prototype chain without a time value: snapshot-date-prototype

### state.snapshot.tojson

- tests: `snapshot-tojson` (CS prod)
- positive: snapshot-tojson

### state.snapshot.plain-tojson

- tests: `snapshot-plain-tojson` (CS prod)
- positive: snapshot-plain-tojson

### state.snapshot.structured-clone

- tests: `snapshot-primitives` (CSH dev), `snapshot-structured-clone` (CS prod)
- positive: snapshot-structured-clone
- boundary: snapshot-primitives (number, string, null, undefined, NaN, bigint, boolean, -0)

### state.snapshot.event-target

- tests: `snapshot-event-target` (CSH dev)
- positive: snapshot-event-target

### state.snapshot.uncloneable

- tests: `snapshot-symbol-uncloneable` (CSH dev), `snapshot-uncloneable` (CS prod)
- positive: snapshot-uncloneable, snapshot-symbol-uncloneable (symbol and function)
- function with toJSON: snapshot-function-tojson

### state.snapshot.warning

- tests: `snapshot-symbol-uncloneable` (CSH dev), `snapshot-warning` (CS dev)
- positive: snapshot-warning, snapshot-symbol-uncloneable (one warning for two values)

### state.snapshot.warning-prod

- tests: `dev-production-no-warnings` (CSH prod), `snapshot-warning-prod` (CS prod)
- positive: snapshot-warning-prod, dev-production-no-warnings

### state.snapshot.warning-ignored

- tests: `snapshot-warning-ignored` (CSH dev)
- positive: snapshot-warning-ignored

### state.snapshot.tracking

- tests: `snapshot-svelte-date` (CSH prod), `snapshot-tracking` (CSH prod)
- positive: snapshot-tracking, snapshot-svelte-date

### state.snapshot.server-declaration

- tests: `snapshot-server-declaration` (S prod) (xfail)
- positive: snapshot-server-declaration (xfail)

## 06-state-eager.md

### state.eager.anywhere

- tests: `eager-anywhere` (compile), `eager-anywhere-module` (compile), `eager-pending-const-tag` (C dev async)
- positive: eager-anywhere, eager-anywhere-module, eager-pending-const-tag ({@const})

### state.eager.outside-reaction

- tests: `eager-declaration-derived` (CSH prod), `eager-outside-reaction` (CS prod)
- positive: eager-outside-reaction, eager-declaration-derived (declaration initializer)

### state.eager.no-pending

- tests: `eager-no-pending` (CSH prod)
- positive: eager-no-pending

### state.eager.pending

- tests: `eager-pending` (C prod async), `eager-pending-const-tag` (C dev async), `eager-pending-derived` (C dev async), `eager-pending-new-branch` (C prod async)
- positive: eager-pending
- interactions: eager-pending-derived (in $derived, if block), eager-pending-const-tag ({@const}), eager-pending-new-branch (branch created while pending)
- modes: client + experimental.async only (server: n/a, no pending batches; without experimental.async: n/a, no pending batches)

### state.eager.server

- tests: `eager-declaration-derived` (CSH prod), `eager-server` (S prod)
- positive: eager-server, eager-declaration-derived

## 07-state-modules.md

### state.export.reassigned

- tests: `export-reassigned` (compile-error), `export-reassigned-destructured` (compile-error), `export-reassigned-let-top-level` (compile-error), `export-reassigned-raw` (compile-error), `export-reassigned-update` (compile-error)
- negative: export-reassigned, export-reassigned-update, export-reassigned-raw, export-reassigned-destructured, export-reassigned-let-top-level
- near miss: export-not-reassigned

### state.export.reassigned-specifier

- tests: `export-reassigned-alias` (compile-error), `export-reassigned-default` (compile-error), `export-reassigned-specifier` (compile-error)
- negative: export-reassigned-specifier, export-reassigned-alias, export-reassigned-default

### state.export.module-script

- tests: `export-module-script` (compile-error), `export-module-script-let-function` (compile-error)
- negative: export-module-script, export-module-script-let-function

### state.export.instance-script

- tests: `export-instance-const-ok` (compile), `export-instance-var-reassigned` (compile-error)
- negative: export-instance-var-reassigned
- near miss: export-instance-const-ok
- export let: implementation-defined code (Annex E)

### state.export.not-reassigned

- tests: `export-not-reassigned` (compile)
- positive: export-not-reassigned

### state.module.declarations

- tests: `module-declarations` (C prod)
- positive: module-declarations

### state.module.shared

- tests: `module-script-nested-export` (CSH prod), `module-script-shared` (CS prod), `module-shared` (CS prod)
- positive: module-shared (Svelte module), module-script-shared (module script), module-script-nested-export

### state.module.import-reactive

- tests: `module-script-nested-export` (CSH prod), `module-shared` (CS prod)
- positive: module-shared, module-script-nested-export (nested proxy exported from a module script)

### state.passing.value

- tests: `passing-state` (CSH prod)
- positive: passing-state

### state.passing.proxy

- tests: `passing-proxy-prop-push` (CSH prod), `passing-state` (CSH prod)
- positive: passing-state, passing-proxy-prop-push (as a prop)

### state.passing.accessor

- tests: `passing-closure-getter` (CSH prod), `passing-define-property-accessor` (CSH prod), `passing-state` (CSH prod)
- positive: passing-state, passing-closure-getter, passing-define-property-accessor

## 08-state-dev-diagnostics.md

### state.dev.production

- tests: `dev-equality-production` (CSH prod), `dev-production-no-warnings` (CSH prod)
- positive: dev-equality-production, dev-production-no-warnings (console, stale assignment, ownership, snapshot)

### state.dev.equality-operator

- tests: `dev-equality-array-target` (C dev) (xfail), `dev-equality-operator` (CSH dev), `dev-equality-production` (CSH prod)
- branches (===, !==, ==, !=): dev-equality-operator
- negative: dev-equality-operator (proxy vs proxy), dev-equality-production
- boundary: dev-equality-array-target (xfail)

### state.dev.equality-array-methods

- tests: `dev-equality-array-methods` (CSH dev), `dev-equality-array-target` (C dev) (xfail)
- positive: dev-equality-array-methods

### state.dev.equality-array-methods-range

- tests: `dev-equality-includes-from-index` (C dev), `dev-equality-negative-from-index` (C dev)
- positive: dev-equality-includes-from-index (positive fromIndex for the three methods)
- boundary: dev-equality-negative-from-index (negative fromIndex: indexOf scans from 0 and warns, lastIndexOf scans no index)
- level: both tests inspect warnings in test(), so they declare level: 'diagnostic'

### state.dev.console-log

- tests: `dev-console-log` (CSH dev), `dev-console-log-error-trace-warn` (CH dev), `dev-console-log-methods` (CSH dev), `dev-console-log-original-call` (CH dev), `dev-production-no-warnings` (CSH prod)
- positive: dev-console-log (log), dev-console-log-methods (info, debug, dir, group, groupCollapsed), dev-console-log-error-trace-warn (error, trace, warn)
- original call still happens with the original arguments: dev-console-log-original-call (the logged entries include the call with the proxy itself; the snapshot log is implementation-defined and not asserted)
- prod: dev-production-no-warnings

### state.dev.console-log-syntactic

- tests: `dev-console-log-indirect` (C dev)
- negative: dev-console-log-indirect

### state.dev.console-log-no-proxy

- tests: `dev-console-log-no-proxy` (CSH dev)
- negative: dev-console-log-no-proxy, dev-console-log-methods (array containing a proxy)

### state.dev.assignment-value-stale

- tests: `dev-assignment-value-stale` (CSH dev), `dev-assignment-value-stale-bindings-ok` (C dev), `dev-production-no-warnings` (CSH prod)
- positive: dev-assignment-value-stale, dev-assignment-value-stale-bindings-ok (warns once, on the assigning click)
- prod: dev-production-no-warnings

### state.dev.assignment-value-stale-statement

- tests: `dev-assignment-value-stale-bindings-ok` (C dev), `dev-assignment-value-stale-statement` (CSH dev)
- negative: dev-assignment-value-stale-statement, dev-assignment-value-stale-bindings-ok (bind:this, bind:group, function bindings, non-proxy member)

### state.dev.ownership-mutation

- tests: `dev-ownership-context-ok` (CSH dev), `dev-ownership-mount-root` (C dev), `dev-ownership-mutation` (CSH dev), `dev-ownership-mutation-renamed` (CH dev) (xfail), `dev-ownership-mutation-repeated` (CSH dev), `dev-production-no-warnings` (CSH prod)
- positive: dev-ownership-mutation, dev-ownership-mutation-repeated (again after replacement)
- negative: dev-ownership-mount-root (no parent), dev-ownership-context-ok (context, not a prop), dev-production-no-warnings (prod)
- renamed prop: dev-ownership-mutation-renamed (xfail)

### state.dev.ownership-rest

- tests: `dev-ownership-mutation-rest` (CH dev)
- negative: dev-ownership-mutation-rest

### state.dev.ownership-mutation-bound

- tests: `dev-ownership-function-binding-ok` (CSH dev), `dev-ownership-mutation-bound` (CSH dev), `dev-ownership-path-non-proxy` (CH dev), `dev-ownership-unset` (CH dev)
- negative: dev-ownership-mutation-bound (bind:), dev-ownership-function-binding-ok (function binding), dev-ownership-unset (fallback), dev-ownership-path-non-proxy (class instance)

### state.dev.ownership-binding

- tests: `dev-ownership-binding` (CSH dev), `dev-ownership-binding-unset-ok` (CSH dev)
- positive: dev-ownership-binding
- negative: dev-ownership-binding-unset-ok (unset prop with fallback)

### state.dev.ownership-ignore

- tests: `dev-ownership-ignore` (CSH dev)
- positive: dev-ownership-ignore
