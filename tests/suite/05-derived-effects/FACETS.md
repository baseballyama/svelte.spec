# Facet checklist: 05-derived-effects

For each requirement of `spec/05-derived-effects` this file lists the facets of CONTRIBUTING-style completeness (basic case, edge inputs, negative paths, modes, interactions, dynamic updates, algorithm branches) and the tests that cover them, or `n/a` with the reason. Test names are directories of this folder.

Facets that are `n/a` for the whole chapter, unless a requirement says otherwise:

- **legacy mode**: `n/a`: runes, and therefore every requirement of this chapter, only exist in runes mode; using a rune in a legacy component is specified by 01-source-text (mode determination).
- **server mode for effects**: `n/a`: effects never run on the server ([[effect.server]]); runtime tests of effect behavior use `modes: ['client', 'hydrate']`, and server behavior is covered by the `effect.server*` requirements.
- **compile kinds**: compile tests run with `generate: 'client'` only; the server compiler reports the same codes (not separately testable by the harness).

## Derived state (01-derived.md)

### derived.arguments
- basic: `derived-no-arguments`, `derived-by-no-arguments`
- boundary (0, 2, spread): `derived-two-arguments`, `derived-by-two-arguments`, `derived-spread-argument`, `derived-by-spread-argument`
- negative: all of the above (compile-error `rune_invalid_arguments_length`); near-miss positive: `derived-placement-valid-forms`
- modes: component `derived-*-arguments`; Svelte module `derived-arguments-module`

### derived.placement.invalid
- each placement branch: expression statement `derived-placement-expression-statement`; argument `derived-by-placement-argument`; assignment `derived-placement-assignment`; static field `derived-placement-static-field`; computed field `derived-placement-computed-field`; method assignment `derived-placement-method-assignment`; nested constructor statement `derived-placement-constructor-nested`; `return this.x = ...` `derived-placement-constructor-return` (expected failure of the reference); `{@const}` `derived-placement-const-tag`
- modes: module `derived-placement-module`

### derived.placement.valid
- basic (let/const/destructuring/nested function/fields/constructor): `derived-placement-valid-forms`
- edge: literal key `this['x']`/`this[0]` `derived-placement-constructor-literal`; shadowing names `derived-in-nested-function-shadowing`; private field of same name `derived-field-and-private-field-assignment-compile`
- modes: module, `var`, array pattern `derived-placement-valid-module`

### derived.export
- each branch: `export const` in module `derived-export-const-module`; specifier `derived-export-specifier-module`; `export default` in module `derived-export-default-module`; `export default` in component `derived-export-default-component`; instance `export const` `derived-export-instance`; `export let` `derived-export-let-instance`
- near-miss positive: exporting a getter function `derived-export-getter-function`

### derived.override.const
- negative: assignment `derived-const-assignment`, update `derived-const-update`, module `derived-const-assignment-module`
- near-miss positive: `let` `derived-let-assignment`; property mutation of a private derived field `derived-private-field-mutation-compile`

### derived.override.const-binding
- negative: `derived-const-binding`; positive (let, destructured let): `derived-let-binding-compile`

### derived.referenced-locally
- basic: `derived-referenced-locally`
- branches (destructured variable, class field initializer, rune argument): `derived-referenced-locally-forms`
- negative (no warning in closure, in derived expression, template): `derived-referenced-in-closure`; `$inspect` argument (dev) `derived-referenced-locally-inspect`

### derived.destructure
- basic object / array: `derived-destructure-object`, `derived-destructure-array`
- edge: nested + default + rest `derived-destructure-nested-defaults-rest`; empty array, elisions, `undefined` vs `null` defaults `derived-destructure-array-empty-and-holes`; symbol keys in rest `derived-destructure-rest-symbols`; string value `derived-destructure-from-derived`; getters `derived-destructure-by-getters`
- evaluated once per change: `derived-destructure-nested-defaults-rest`
- independence of variables: `derived-destructure-independent-variables`
- dev: `derived-basics-dev`
- non-iterable array-like: `n/a`: implementation-defined (Annex E)

### derived.destructure.iterable
- basic (generator, one iteration per evaluation, after change): `derived-destructure-iterator`

### derived.destructure.override
- basic: `derived-destructure-override`

### derived.not-callable
- basic (no throw at declaration, TypeError on read): `derived-by-not-callable`

### derived.lazy
- basic: `derived-lazy-unread`; class field `derived-class-field-lazy`
- async mode: `derived-basics-async-mode`
- server: `derived-lazy-unread` (all modes)

### derived.lazy.expression
- callee of a zero-argument call: `derived-expression-callee-lazy` (expected failure of the reference, see the NOTE in the spec)
- member call, call with arguments, `const` initialized later: `derived-expression-evaluated-lazily`
- hoisted function and arrow declared before: `derived-dependency-hoisted-function`

### derived.component-context
- basic + first evaluation in an event handler: `derived-component-context`
- server: same test (server mode renders with context)

### derived.memo
- basic: `derived-memoized`
- server: `derived-ssr-memoized`, `derived-server-memo-with-module-derived`
- dev / async: `derived-basics-dev`, `derived-basics-async-mode`
- dynamic (reconnect after removal): `derived-disconnect-reconnect-block`

### derived.lazy.recompute
- basic: `derived-recompute-on-read`, `derived-connected-not-eager`
- read outside reaction then template: `derived-class-field-read-outside-reaction`
- after reader removed and re-inserted: `derived-disconnect-reconnect-block`
- server branch: `derived-read-then-dependency-write`

### derived.read.current
- basic: `derived-read-in-handler-current`
- chain of deriveds, several writes: `derived-read-current-chain-in-handler`
- read between two writes: `derived-write-read-write`
- module derived during init: `derived-server-memo-with-module-derived`
- async mode: `derived-basics-async-mode`

### derived.deps.sync
- basic through function: `derived-dependency-through-function`, `derived-dependency-hoisted-function`
- inside a block: `derived-dependencies-conditional-block`

### derived.deps.dynamic
- basic: `derived-dynamic-dependencies`; with block removal/re-creation `derived-dependencies-conditional-block`

### derived.deps.untrack
- basic: `derived-untrack-dependency`, `derived-untrack-multiplier` (value used on next change)

### derived.deps.created-in-reaction
- async off: `derived-created-in-effect-dependency`, `derived-created-in-effect-nested-reader`
- async on: `derived-created-in-effect-dependency-async`

### derived.equality
- basic: `derived-equal-value-not-propagated`, `derived-chain-unchanged-stops`, `derived-chain-effect-only-on-change`
- edge: NaN `derived-equality-nan`; ±0 `derived-equality-signed-zero`; new object `derived-equality-new-object`; same reference, null vs undefined `derived-equality-same-reference`
- intermediate unchanged derived read first: `derived-chain-cascade`
- per destructured variable: `derived-destructure-independent-variables`
- module class field: `derived-module-class-instance-effects`
- async mode: `derived-basics-async-mode`

### derived.consistency
- diamond: `derived-diamond-consistent`; cascade `derived-chain-cascade`

### derived.no-proxy
- basic: `derived-value-not-proxied`; proxy value `derived-of-state-proxy-mutation`; override with same/copy `derived-override-object-identity`

### derived.error
- basic + not re-evaluated until dependency change: `derived-throws`
- override replaces error: `derived-override-after-error`
- within a boundary: `derived-error-in-boundary`

### derived.error.boundary
- basic: `derived-error-in-boundary`
- server: `n/a`: server rendering has no reactivity; errors of the first render are specified by 16-special-elements

### derived.self-reference
- dev, direct: `derived-references-self`
- dev, through another derived, after a first successful evaluation: `derived-references-self-indirect`
- prod: `derived-references-self-prod`, `derived-references-self-handler-read` (exception catchable; its type is implementation-defined)

### derived.inert
- basic (warning, stale value): `derived-inert-after-destroy`
- negative (no write, no warning): `derived-inert-no-write`; owner not destroyed (root): `effect-root-derived-after-component-destroyed`

### derived.inert.teardown
- basic: `derived-inert-teardown`

### derived.unsafe-mutation
- basic source: `derived-unsafe-mutation`; proxy property `derived-unsafe-mutation-proxy-property`; indirect call `derived-unsafe-mutation-indirect`; derived assigned inside derived `derived-assign-derived-inside-derived`
- dev: `derived-unsafe-mutation-dev`
- legacy: `n/a`: the check is specified for runes mode only (NOTE; Annex B)

### derived.unsafe-mutation.exceptions
- each branch: untrack and local state `derived-mutation-allowed-cases`, `derived-unsafe-mutation-untrack-mirror`; effect created in derived `derived-unsafe-mutation-effect-in-derived`

### derived.override.stale
- basic: `derived-override-stale-equal` (expected failure of the reference)

### derived.override
- basic: `derived-override`, `derived-override-notifies`
- edge: equal value notifies nothing `derived-override-object-identity`; derived of derived before first read `derived-override-of-derived-before-read`; after error `derived-override-after-error`; during initialization (client + server) `derived-override-during-init`; `undefined` `derived-override-undefined` (expected failure on server)
- server: `derived-ssr-override`

### derived.override.binding
- text: `derived-binding-override`; number/range with reset: `derived-override-binding-range`; initial render via getter `derived-override-during-init`; compile positive `derived-let-binding-compile`

### derived.override.reset
- basic: `derived-override`, `derived-override-then-dependency-write`; never evaluated before `derived-override-before-first-read`, `derived-override-of-derived-before-read`
- server: `n/a`: replaced by derived.server.override

### derived.override.update
- postfix/prefix/BigInt, client and server: `derived-override-update-expressions`

### derived.class-field
- basic: `derived-class-fields`, `derived-class-field-lazy`
- constructor literal key: `derived-placement-constructor-literal` (client), `derived-field-literal-key-server` (expected failure on server)
- module-level instance: `derived-module-class-instance-effects`
- created by another derived and read outside reaction: `derived-class-field-read-outside-reaction`

### derived.class-field.override
- basic: `derived-class-field-override`; all four declaration forms: `derived-override-class-field-forms`

### derived.module
- basic: `derived-module-level`; override before read `derived-override-of-derived-before-read`; class in module script `derived-module-class-instance-effects`

### derived.server
- basic: `derived-ssr-value`; nested-function and labeled-statement reads `derived-in-nested-function-shadowing`

### derived.server.memo
- basic: `derived-ssr-memoized`; write after read `derived-read-then-dependency-write`; component derived next to module derived `derived-server-memo-with-module-derived`

### derived.server.override
- basic: `derived-ssr-override`; then dependency write `derived-override-then-dependency-write`; `undefined`/`null` `derived-override-undefined` (expected failure); during init `derived-override-during-init`

### derived.server.outside-render
- basic: `derived-server-outside-render`; after a module-level write during render `derived-server-memo-with-module-derived`
- evaluation count: `n/a`: implementation-defined (Annex E)

### effect.owned-derived
- basic: `effect-inside-owned-derived`; effect writing derived-local state `effect-in-derived-updates-local-state`; `$effect.pre` in a class constructed by a derived `effect-pre-in-class-created-by-derived`

### effect.owned-derived.disconnect / effect.owned-derived.reconnect
- basic: `effect-owned-derived-disconnect`
- branch "no teardown function": `n/a`: unobservable (NOTE)

## Effects (02-effects.md)

### effect.placement
- negative: declarator `effect-placement-declarator`, return `effect-placement-return`, sequence `effect-placement-sequence`, argument `effect-pre-placement-argument`, module `effect-placement-module`
- positive: `effect-placement-valid-forms`, `effect-placement-valid-module`; `$effect.root` as expression `effect-root-as-expression`

### effect.placement.ts
- `effect-placement-ts-wrappers` (accepted), `effect-placement-ts-declarator` (rejected)

### effect.arguments
- `effect-no-arguments`, `effect-pre-no-arguments`, `effect-two-arguments`, `effect-spread-argument`, module `effect-arguments-module`

### effect.not-callable
- `$effect`: `effect-not-callable`; `$effect.pre` (throws during init): `effect-pre-not-callable`

### effect.orphan
- event handler: `effect-orphan-event-handler`; timer/module: `effect-orphan`; module function from handler `effect-orphan-module-function`; `$effect.pre`: `effect-pre-orphan`; dev `effect-orphan-dev`; teardown outside flush `effect-in-teardown-outside-flush`

### effect.unowned-derived
- `effect-in-unowned-derived`, `effect-pre-in-unowned-derived`; negative (`$effect.root` allowed): `effect-root-in-derived`

### effect.in-teardown
- `effect-in-teardown`, `effect-pre-in-teardown`; branch where effect_orphan wins: `effect-in-teardown-outside-flush`

### effect.timing.mount
- basic: `effect-not-run-by-mount`, `effect-runs-after-mount`; new branch `effect-timing-new-branch`; created from template expression `effect-created-by-template-expression`; async mode `effect-basics-async-mode`

### effect.timing.update
- `effect-rerun-after-dom-update`; async mode `effect-basics-async-mode`

### effect.timing.microtask
- `effect-rerun-microtask`

### effect.batching
- `effect-batched-writes`; with teardown `effect-teardown-multiple-writes`

### effect.deps.sync
- through function `effect-deps-through-function`; after await `effect-deps-after-await`; timer `effect-deps-timeout`; unrelated write `effect-unrelated-write-no-rerun`

### effect.deps.dynamic
- `effect-dynamic-dependencies`

### effect.deps.untrack
- `effect-untrack`

### effect.deps.granularity
- variable vs property vs derived object: `effect-deps-object-identity`; sibling property, nested array length vs element: `effect-deps-proxy-sibling-property`

### effect.teardown.rerun
- `effect-teardown`; template-created effect `effect-created-by-template-expression`; dev `derived-basics-dev`; async `effect-basics-async-mode`

### effect.teardown.destroy
- `effect-teardown`, `effect-not-run-by-mount`; child component props `effect-teardown-child-props-on-destroy`; helper module function `effect-in-helper-function-destroyed-with-component`; root destroy: see effect.root.destroy

### effect.teardown.non-function
- `effect-non-function-return`

### effect.teardown.this
- `effect-teardown-this`

### effect.teardown.order
- `effect-destroy-order`, `effect-nested-rerun`, `effect-nested-destroyed-with-parent`

### effect.teardown.values
- state + derived: `effect-teardown-sees-previous-values`; on destroy `effect-teardown-on-destroy-sees-previous-values`; derived not read by the effect `effect-teardown-reads-unread-derived`; write by an earlier sibling effect `effect-teardown-sees-value-before-sibling-write`; several writes `effect-teardown-multiple-writes`; component props `effect-teardown-child-props-on-destroy`; nested effects `effect-nested-destroyed-with-parent`; dev `derived-basics-dev`; async `effect-basics-async-mode`
- number of derived evaluations for teardowns: `n/a`: implementation-defined (Annex E)

### effect.teardown.write
- `effect-teardown-writes-applied`; deriveds read after the write `effect-teardown-write-then-read-derived`; assignment of a derived `effect-teardown-assigns-derived`
- teardown writes combined with derived assignments made before the flush (svelte samples `effect-teardown-assigned-derived-*`, `effect-teardown-eager-block-*`): not yet specified; see the chapter report

### effect.nested.rerun
- `effect-nested-rerun`; created by `$effect.pre` `effect-created-by-pre-reruns-with-parent`; nested pre `effect-pre-nested-runs-immediately`; child write re-runs parent `effect-pre-child-write-reruns-parent`; template expression `effect-created-by-template-expression`

### effect.nested.destroy
- `effect-destroy-order`, `effect-skipped-when-destroyed`; each item `effect-in-each-item`; parent branch removed by child effect `effect-order-child-removes-parent-branch`; nested effect whose dependency was written `effect-nested-destroyed-with-parent`

### effect.class
- class `$effect`: `effect-in-class-constructor`; class `$effect.pre` (incl. subclass) `effect-pre-in-class-constructor`; module helper function `effect-in-helper-function-destroyed-with-component`; class constructed by derived `effect-pre-in-class-created-by-derived`

### effect.self-invalidation
- settles: `effect-self-invalidation-settles`, `effect-self-invalidation-mount-and-ssr`; write without read: `effect-write-without-read`; write in untrack of a read value `effect-self-invalidation-untrack-write`; via child pre `effect-pre-child-write-reruns-parent`

### effect.update-depth
- one effect `effect-update-depth-exceeded`; two effects `effect-update-depth-two-effects`; dev + recovery `effect-update-depth-recovers`; error boundary `effect-update-depth-boundary`
- iteration count: `n/a`: implementation-defined (Annex E)

### effect.pre.init
- `effect-pre-runs-during-init`; class constructor `effect-pre-in-class-constructor`; nested pre and child write `effect-pre-child-write-reruns-parent`; not callable `effect-pre-not-callable`

### effect.pre.immediate
- nested in a pre during a later flush: `effect-pre-nested-runs-immediately`; inside `$effect.root` from an event handler: `effect-pre-created-in-handler-root`

### effect.pre.timing
- `effect-pre-before-dom-update`, `effect-order-pre-later-round`; async `effect-basics-async-mode`

### effect.pre.like-effect
- nested + teardown: `effect-pre-nested-teardown`; dependency tracking: `effect-unrelated-write-no-rerun`

### effect.order.rounds
- `effect-order-nested-later-round`, `effect-order-pre-later-round`, `effect-created-by-pre-reruns-with-parent`

### effect.order.siblings
- `effect-order-tree-order`, `effect-order-nested-in-template`, `effect-order-non-deferred`, `effect-order-nested-later-round`; write order and derived dependency `effect-order-independent-of-write-order`; pre-created vs template-created `effect-order-pre-child-before-template-effect`

### effect.order.component
- `effect-order-child-first`, `effect-order-non-deferred`, child removing parent `effect-order-child-removes-parent-branch`; async `effect-order-component-async-mode`

### effect.order.pre-before-user
- `effect-order-pre-before-user`, `effect-order-pre-later-round`, `effect-unrelated-write-no-rerun`; async `effect-basics-async-mode`

### effect.server
- `effect-runs-after-mount`, `effect-root-statement-server`, `effect-root-module`, `effect-tracking-server`, `effect-tracking-template-and-script`, `effect-self-invalidation-mount-and-ssr`, `effect-arguments-server`

### effect.server.arguments
- statement and expression positions: `effect-arguments-server`

## Effect roots (03-effect-root.md)

### effect.root.arguments
- `effect-root-no-arguments`, `effect-root-two-arguments`, `effect-root-spread-argument`, module `effect-root-arguments-module`

### effect.root
- `effect-root-lifecycle`, `effect-root-in-handler`, `effect-root-module`, `effect-root-nested-roots`, `$effect.pre` in a root created by a handler `effect-pre-created-in-handler-root`

### effect.root.untracked
- `effect-root-not-tracked`

### effect.root.destroy
- `effect-root-lifecycle`, `effect-root-nested-roots`, `effect-root-created-by-pre-effect`

### effect.root.independent
- component destroyed: `effect-root-outlives-component`, `effect-root-derived-after-component-destroyed`; parent effect re-runs: `effect-root-inside-effect`, `effect-root-created-by-pre-effect`; nested roots `effect-root-nested-roots`

### effect.root.in-derived
- unowned derived: `effect-root-in-derived`; owned derived re-evaluated: `effect-root-in-owned-derived`

### effect.root.server
- `effect-arguments-server`, `effect-root-nested-roots`

## Tracking (04-effect-tracking.md)

### effect.tracking
- true branches (effect, pre, template, derived): `effect-tracking-contexts`, `effect-tracking-template-and-script`
- false branches: script/handler/untrack/teardown/root `effect-tracking-contexts`; derived read in handler `effect-tracking-derived-read-in-handler`; after await `effect-tracking-after-await`; transition function and binding setter `effect-tracking-transition-and-binding`
- server: `effect-tracking-server`, `effect-tracking-template-and-script`
- negative arguments: `effect-tracking-argument` (state.rune.no-arguments)

## Pending (05-effect-pending.md)

### effect.pending
- template/derived/effect/script: `effect-pending-in-reactions`, `effect-pending-root-boundary`, `effect-pending-untracked` (expected failure), declaration `effect-pending-declaration` (expected failure)
- no boundary: `effect-pending-no-boundary-module`; svelte:boundary with update: `effect-pending-in-boundary`
- non-zero count: `n/a` here: specified with asynchronous work by 08-async

### effect.pending.outside
- `effect-pending-outside-reaction`

## Tests for requirements of other chapters

- `effect-active-renamed` (state.rune.renamed-effect-active), `effect-tracking-argument` (state.rune.no-arguments), `effect-pending-spread-argument` and the other `*-spread-argument` tests (state.rune.spread), `derived-created-in-effect-nested-reader` (reactivity.owned.nested-effect).
