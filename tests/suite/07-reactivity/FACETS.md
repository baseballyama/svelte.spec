# Facet checklist: 07-reactivity

For each requirement of `spec/07-reactivity` this file lists the facets of CONTRIBUTING-style completeness (basic case, edge inputs, negative paths, modes, interactions, dynamic updates, algorithm branches) and the tests that cover them, or `n/a` with the reason. Test names are directories of this folder unless prefixed with another area.

Facets that are `n/a` for the whole chapter, unless a requirement says otherwise:

- **server mode**: `n/a` for every requirement except `reactivity.server.*`: the server does not run the reactivity machine (no effects, writes schedule nothing, [[sec-reactivity-server]]). Runtime tests of the machine use `modes: ['client', 'hydrate']`; tests whose observable output is the same on the server keep the default modes.
- **hydrate mode**: hydration creates the same effects as a client mount; it is run wherever the test does not depend on a fresh mount (excluded with a reason in the description otherwise, e.g. `effect-order-mount`, module state shared between modes in `template-getter-write-*`). Expected failures whose entry names the client mode stay client only (said in their descriptions).
- **legacy mode**: `n/a`: the operations of this chapter are specified for runes mode; the legacy differences (SafeEquals, MarkReactions step 1.a, the runes flag of CheckMutation and self-invalidation) are specified and tested by Annex B (`91-legacy`).
- **experimental.async on**: `n/a` here unless stated: the differences (owned sources are dependencies, Tick step 1, batches that coexist) are specified by 08-async and tested in `08-async`.
- **dev / prod**: tests run in production mode by default; development-mode variants exist where the spec says the behavior is the same in both modes or differs (`derived_references_self` is development only; `derived_inert`, `state_unsafe_mutation`, `effect_update_depth_exceeded` in both).
- **messages**: never asserted (Annex E). Error codes are asserted only through `runtimeError` (relaxed by the harness below the diagnostic level).

## Signals (01-signals.md)

### reactivity.version.new-on-change
- basic (source written and written back re-runs direct readers): `version-write-back-reruns-effect`
- interaction with a derived (the derived stops the propagation): `version-write-back-derived-cutoff`

### reactivity.version.derived-keeps-version
- basic: `derived-equal-value-cutoff`; after a write-back: `version-write-back-derived-cutoff`; `+0` / `-0`: `equality-signed-zero-derived`

### reactivity.equality.strict
- basic (same primitive, `$state` and `$state.raw`): `equality-same-primitive-no-rerun`
- edge values (`null` vs `undefined`, `'1'` vs `1`, booleans, repeated writes): `equality-strict-edge-values`; BigInt: `equality-bigint`; deriveds: `equality-nan-derived`

### reactivity.equality.nan
- source: `equality-nan-is-change`; derived re-evaluated to NaN: `equality-nan-derived`

### reactivity.equality.signed-zero
- source (keeps +0, also for a read right after the write): `equality-signed-zero`

### reactivity.equality.signed-zero-derived
- derived (keeps +0, no re-run, a read returns +0): `equality-signed-zero-derived`

### reactivity.equality.object-identity
- proxy-backed `$state` object written again: `equality-object-identity`; `$state.raw` object mutated then written again, and a structurally equal copy: `equality-raw-object-identity`

### reactivity.owned.proxy
- state proxy and SvelteMap created in a derived: `derived-owned-proxy-mutation-allowed`; SvelteSet, SvelteDate, SvelteURL (with searchParams), and sources an instance creates lazily while a nested derived reads it: `derived-owned-reactive-classes-mutation-allowed`
- negative (writes to reactive-class instances created elsewhere are refused): owned by 20-stdlib-reactivity (`lib.reactivity.*`); proxies created elsewhere: `unsafe-mutation-in-derived-proxy-operations`

### reactivity.source.read-after-write
- `source-read-after-write`

## Tracking (02-tracking.md)

### reactivity.get.tracks
- basic: `get-registers-dependency`; proxy property only (a sibling property is not a dependency): `get-tracks-proxy-property`
- negative (signal read only for a nested flush's commit is not a dependency): `flushsync-in-effect-renders-each`
- interactions: run record of the enclosing run keeps a derived connected `derived-disconnect-keeps-read-of-enclosing-run`; re-entered effect `flushsync-reentered-effect-dependencies` (expected failure, Annex F); replaced reader of a derived chain `derived-chain-reader-replaced`

### reactivity.get.dynamic
- effect: `dynamic-dependencies`; derived (dropped and new dependency): `get-dynamic-derived`; stale edge: `derived-stale-edge-no-rerun`
- block effect whose dependencies change in a nested `flushSync()` of a user effect: `flushsync-nested-commit-block-dependencies`; derived re-evaluated by a read outside any reaction before the flush: `derived-read-outside-effect-before-flush-new-dependency`

### reactivity.get.dedupe
- effect: `duplicate-reads-single-dependency`; derived read twice, reading a source three times: `get-dedupe-derived`

### reactivity.get.no-reaction
- event handler and script top level: `reads-outside-reactions-untracked`; timer and promise callbacks of an effect, function of an `$effect.root`: `get-no-reaction-callbacks-and-roots`; teardowns: see `reactivity.get.teardown-untracked`
- branch effect function (template creation code): covered by every template test whose static reads do not re-create the branch; no separate test (`n/a`: not distinguishable from the template's render effects without inspecting internals)

### reactivity.get.teardown-untracked
- teardown of an effect: `teardown-reads-untracked`; teardown of an effect owned by a derived, run while another effect reads the derived: `teardown-of-derived-owned-effect-untracked`
- suspended owned effect of a derived that a running derived disconnects: `derived-suspended-teardown-untracked`, `derived-suspended-teardown-write` (expected failures, Annex F)

### reactivity.owned.derived
- `derived-owned-state-not-dependency`

### reactivity.owned.effect-sync
- source created by the run, read and written: `effect-owned-state-sync-mode`
- branch: the written source reaches the effect through a derived created elsewhere (mutation `runtime.js:340` of Annex G): `effect-owned-source-through-derived-no-rerun`
- derived created by the run is not a dependency: `05-derived-effects/derived-created-in-effect-dependency` (`derived.deps.created-in-reaction`)
- async mode: 08-async

### reactivity.owned.nested-effect
- `nested-effect-depends-on-parent-owned-source`, `05-derived-effects/derived-created-in-effect-nested-reader`

### untrack.reads
- sources (effect and derived): `untrack-read-not-tracked`; derived read in untrack (still evaluated, current value): `untrack-derived-read`

### untrack.returns
- `untrack-returns-value`; called once, with no arguments, undefined result, identity of an object result, on client and server: `untrack-call-shape`

### untrack.nested
- `untrack-restores-tracking`

### untrack.throws
- `untrack-exception-restores-tracking`

## Writes (03-writes.md)

### reactivity.set.unsafe-mutation.derived
- basic (prod, dev): `unsafe-mutation-in-derived`, `unsafe-mutation-in-derived-dev`
- edge: equal value is refused too, refused writes leave the source unchanged: `unsafe-mutation-in-derived-equal-value`; every proxy operation (new property, delete, defineProperty, length, push): `unsafe-mutation-in-derived-proxy-operations`
- branch: a template expression with a call is memoized in a derived: `unsafe-mutation-in-memoized-template-call`
- uncaught, rethrown by an effect from a microtask flush: `effect-error-without-boundary-microtask`

### reactivity.set.unsafe-mutation.block
- `{#if}` condition: `unsafe-mutation-in-block-expression`; `{#each}` collection: `unsafe-mutation-in-each-expression`; `{#key}` expression: `unsafe-mutation-in-key-expression`; `{#await}` expression: `unsafe-mutation-in-await-expression`; `{@render}` snippet expression: `unsafe-mutation-in-render-tag-expression`; `<svelte:element this>`: `unsafe-mutation-in-svelte-element-this`; dynamic component: `unsafe-mutation-in-dynamic-component-expression`
- `{:else if}` condition: `n/a` as a separate test: evaluated by the same block effect as the `{#if}` condition
- `{@html}` expression: `n/a`: not one of the expressions of the requirement (10-template-tags specifies how the tag is evaluated; the reference evaluates it in a template effect, where writes are allowed by [[reactivity.set.effects-may-write]])
- server mode: `n/a`: server rendering runs no block effects

### reactivity.set.unsafe-mutation.owned
- `derived-owned-state-not-dependency`, `derived-owned-reactive-classes-mutation-allowed`

### reactivity.set.unsafe-mutation.untracked
- `derived-untracked-write-allowed`

### reactivity.set.unsafe-mutation.eager
- `$inspect(...).with`: `unsafe-mutation-in-eager-effect`; `$state.eager`: `n/a` here (its eager effect has no user callback that could write)

### reactivity.set.effects-may-write
- user effect: `effect-write-allowed`; pre effect: `pre-effect-write-allowed`; render effect through a getter: `render-effect-write-allowed`; getter in a newly created branch, and one that also creates an effect: `template-getter-write-new-branch`, `template-getter-write-creates-effect`
- negative branch (memoized template call): `unsafe-mutation-in-memoized-template-call`

### reactivity.set.schedules
- `set-does-not-run-effects-synchronously`; several handlers in one task, proxy write: `batch-coalesce-across-handlers`

### reactivity.set.self-invalidation
- write after read / before read: `effect-self-invalidation-bounded`, `effect-write-then-read-reruns-once`
- through deriveds (each branch of the rule): `self-invalidation-through-derived`, `effect-write-after-read-through-derived` (expected failure, Annex F), `self-invalidation-read-write-read-through-derived` (expected failure, Annex F)
- negative: untracked write `effect-untracked-write-no-self-invalidation`; source not read `effect-write-unread-source-no-self-rerun`; owned source `effect-owned-source-through-derived-no-rerun`
- pre effect: `pre-effect-self-invalidation-settles`
- with flushSync: `flushsync-after-self-invalidation`, `flushsync-in-effect-keeps-pre-effects`

### reactivity.set.self-invalidation.nested
- first run: `nested-run-writes-invalidate-parent`; re-run during a commit: `nested-pre-write-reruns-parent-during-commit`

## Deriveds (04-deriveds.md)

### reactivity.derived.lazy / reactivity.derived.unread-not-evaluated
- `derived-lazy`; read only in a branch that is not rendered: `derived-lazy-unrendered-branch`
- assigned before it is read: `derived-assigned-before-read`

### reactivity.derived.memo
- outside reactions: `derived-memoized`; dropped dependency: `get-dynamic-derived` (development mode, see "Test isolation"), `derived-stale-edge-no-rerun` (expected failure); after a nested flush that leaves a batch of the reference behind: `nested-flush-later-derived-memo` (expected failure, `sec-annex-f-nested-flush-leak`)

### reactivity.derived.pull
- `derived-read-after-write-up-to-date`; after reconnection: `derived-reconnect-conditional-read`

### reactivity.derived.evaluated-by-dependents
- `derived-connected-evaluated-in-flush`, `16-special-elements/boundary-derived-outside-*`

### reactivity.derived.maybe-dirty-check
- `derived-chain-cutoff`, `derived-equal-value-cutoff`

### reactivity.derived.check-order
- `dirty-check-stops-at-first-change`; guarded template expression: `if-guard-check-order`

### reactivity.derived.glitch-free
- diamond: `diamond-glitch-free`; paths of unequal length: `derived-unequal-paths-glitch-free`

### reactivity.derived.error-value
- error after a successful run: `derived-error-memoized`; error on the first run, then recovery: `derived-error-first-run-recovers`
- second read of a derived that reads itself: `derived-references-self-reread` (expected failure, Annex F)

### reactivity.derived.self-reference
- direct, caught: `derived-references-self`; indirect, uncaught (code checked): `derived-references-self-indirect`
- production mode: `n/a`: implementation-defined (Annex E)
- owner destroyed by the evaluation: `derived-references-self-owner-destroyed`; read by the teardown of an owned effect: `derived-read-in-own-owned-teardown-dev`, `derived-read-in-own-owned-teardown`

### reactivity.derived.inert
- destroyed owner (dev, prod): `derived-inert-warning`, `derived-inert-warning-prod`; inert owner (outro): `derived-inert-paused-warning`
- not connected, after a disconnection that aborted a signal (every read warns): `derived-inert-after-abort-disconnect`

### reactivity.derived.owned-effects
- `derived-owned-effects-destroyed`; teardown of the owned effect runs during the re-evaluation read by an effect: `teardown-of-derived-owned-effect-untracked`

### reactivity.derived.disconnect-owned-effects
- with teardown, without teardown, reconnection: `derived-disconnect-owned-effect-teardown`; abort signal: `abort-signal-derived-owned-effect`
- inside another teardown function: `derived-disconnect-in-teardown-view`

## Effects (05-effects.md)

### reactivity.effect.root-independent
- created in an effect and in a derived: `effect-root-inside-effect-independent`

### reactivity.effect.pre-during-init / reactivity.effect.user-after-mount
- `effect-order-mount`; error of the first run surfaces from the flush, not from mount: `user-effect-first-run-error-not-from-mount`

### reactivity.effect.children
- `nested-effect-destroyed-on-parent-rerun`; child re-runs alone: `effect-child-reruns-independently`; effect created from a template getter: `template-getter-write-creates-effect`

### reactivity.effect.tree-position
- `effect-child-appended-after-first-run`

### reactivity.effect.no-dependencies
- `effect-without-dependencies-runs-once`

### reactivity.effect.children-destroyed-first
- `nested-effect-destroyed-on-parent-rerun`; child whose condition disappears in the same write: `nested-effect-destroy-order-on-write`

### reactivity.effect.teardown-before-rerun
- `effect-order-update`, `effect-child-reruns-independently`

### reactivity.effect.teardown-cleared
- no boundary (not called again before the next run): `teardown-not-repeated-after-throw` (EF, sec-annex-f-teardown-repeated); boundary destroys the effect (not called again by the destruction): `teardown-not-repeated-after-handled-throw` (EF, the same defect)

### reactivity.effect.non-function-return
- number and thenable object, on re-run and destroy: `effect-returns-non-function`

### reactivity.effect.teardown-previous-values / teardown-own-writes / teardown-view-batches / teardown-current-values-outside-flush
- previous values: `teardown-sees-previous-values`, `teardown-sees-previous-values-on-branch-destroy`, `nested-effect-destroy-order-on-write`
- own writes (including equal values): `teardown-sees-own-writes`, `teardown-same-value-write-visible`, `teardown-write-keeps-previous-value`; seen by the re-run: `teardown-write-seen-by-rerun-no-extra-run`
- batches: `teardown-view-across-batches`
- outside a flush: unmount `teardown-unmount-sees-current`; `$effect.root` destroyed by a handler after an unflushed write `teardown-root-destroyed-in-handler-sees-pending-write`
- more cases (assigned deriveds, eager blocks): `05-derived-effects/effect-teardown-view-*`

### reactivity.effect.teardown-on-destroy
- `teardown-order-on-destroy`, `teardown-of-run-destroyed-by-own-flush`

### reactivity.effect.destroyed-not-run
- `destroyed-effect-does-not-run`, `if-guard-check-order`

### reactivity.effect.paused-not-run / reactivity.effect.resume
- `paused-effect-not-run`, `resumed-effect-catches-up`, `13-transitions/outro-paused-content-not-updated`

## Scheduling (06-scheduling.md)

### batch.coalesce
- `multiple-writes-single-run`; several handlers, proxy: `batch-coalesce-across-handlers`

### batch.microtask / batch.microtask-order
- `microtask-flush`; flushSync before the microtask (the microtask does nothing): `flushsync-preempts-microtask`; write after `flushSync(fn)` returned: `write-after-flushsync-callback-microtask`

### reactivity.effect.invalidated-during-traversal / reactivity.effect.traversal-skips-clean-branches
- `pre-effect-invalidated-during-traversal`, `traversal-skips-clean-branches`

### reactivity.effect.eager-block
- `effect-write-reruns-block-eagerly`; `{#if}`/`{:else if}` chain: `effect-write-switches-else-if`; followed by flushSync: `flushsync-in-effect-renders-if`
- more cases: `05-derived-effects/effect-destroyed-each-item-not-run`, `effect-destroyed-if-branch-not-run`

### reactivity.effect.invalidated-during-user-effects
- `effect-invalidated-by-earlier-effect-runs-later`, `flushsync-nested-commit-deferral`, `flushsync-nested-view-restored`

### reactivity.effect.nested-user-order / order-mount / order-update / pre-sees-old-dom
- `nested-user-effect-runs-after-siblings`, `effect-order-mount`, `effect-order-update`; more in `05-derived-effects/effect-order-*`
- user effect invalidated during the traversal by an each block updating an item (internal write) keeps tree order with the effects the write invalidated: `traversal-internal-write-effect-order`

### batch.cascade
- `flushsync-runs-cascading-effects`, `flushsync-nested-pre-effect-not-lost`; through tick: `tick-waits-for-cascading-effects`

### batch.depth-exceeded / batch.depth-exceeded-boundary / batch.depth-limit
- flushSync (prod, dev): `update-depth-exceeded`, `update-depth-exceeded-dev`; microtask flush (uncaught): `update-depth-exceeded-microtask`; nested flushes: `update-depth-counts-nested-flushes` (expected failure, Annex F; the test measures the implementation's limit first and stops the nested variant after twice that many runs, so it assumes only that the limit is the same for every flush, which [[batch.depth-limit]] states); boundary: `update-depth-exceeded-boundary`
- through `tick()` (called before the write, so that its flush runs before the microtask flush): `tick-update-depth-exceeded`
- a deeply nested proxy property read and written by the effect: `update-depth-exceeded-nested-proxy`
- limit not reached: 900 rounds `update-depth-bounded-ok`; 2000 effects in one round `many-effects-reading-derived-mount`; the exact limit: `n/a` (Annex E)

### batch.flushsync.*
- applies: `flushsync-applies-pending`, `flushsync-preempts-microtask`
- idle (also with a callback): `flushsync-applies-pending`, `flushsync-idle-callback-result`
- callback / falsy callback / throwing callback: `flushsync-callback`, `flushsync-falsy-callback`, `flushsync-callback-throws`, `flushsync-callback-throws-pending-flushed` (expected failure, Annex F)
- nested: in a user effect `flushsync-inside-effect`, `flushsync-in-effect-renders-if`, `flushsync-in-effect-renders-each`, `flushsync-nested-view-restored`; in a pre effect's first run `flushsync-in-first-run-of-pre-effect`; during the traversal `flushsync-in-traversal-write-not-dropped`; in an attachment `flushsync-in-attachment-mounts-child`; others listed by coverage

### tick.applies-pending / tick.idle
- `tick-applies-pending`, `tick-waits-for-cascading-effects`; tick's flush surfaces exceptions: `tick-effect-error-without-boundary`, `tick-update-depth-exceeded`; experimental async timing: 08-async

### batch.settled / batch.settled-idle
- `settled-after-change`; async work: 08-async

## Errors (07-errors.md)

### reactivity.error.effect-boundary
- user effect: `effect-error-to-boundary`; pre effect: `pre-effect-error-to-boundary`; render effect: `render-effect-error-to-boundary`

### reactivity.error.effect-no-boundary
- flushSync: `effect-error-without-boundary`; microtask (uncaught): `effect-error-without-boundary-microtask`; first run of a user effect: `user-effect-first-run-error-not-from-mount`
- tick (called before the write): `tick-effect-error-without-boundary`
- after the error, the next write to a dependency is flushed normally: `effect-error-without-boundary`, `effect-error-without-boundary-microtask`, `tick-effect-error-without-boundary`, `user-effect-first-run-error-not-from-mount`

### reactivity.error.effect-no-boundary-ends-flush
- `effect-error-without-boundary-ends-flush`

### reactivity.error.creation
- render effect: `render-error-propagates-from-mount`; pre effect: `pre-effect-error-propagates-from-mount`; negative (user effect): `user-effect-first-run-error-not-from-mount`

### reactivity.error.teardown / teardown-no-boundary
- handled by a boundary: `teardown-error-to-boundary`, `16-special-elements/boundary-catch-teardown-derived`; the destruction continues with the teardowns of sibling effects: `teardown-error-to-boundary-continues`
- not handled: `teardown-error-without-boundary` (the remaining teardowns do not run)

### reactivity.error.derived-boundary
- `derived-error-to-boundary`; derived of a child component prop, with abort signals: `abort-signal-derived-run-in-progress-disconnect`
- negative (owner effect in its first run: the exception propagates to the reader, at mount and in a component created later inside the mounted boundary): `derived-error-first-run-not-to-boundary`
- boundary that has not completed its first run: `derived-error-boundary-incomplete`

## Abort signals (08-abort-signal.md)

- same-run / rerun / reason (effects and deriveds): `abort-signal-rerun`; run in progress when the derived disconnects: `abort-signal-derived-run-in-progress-disconnect`
- destroy: `abort-signal-destroy`; derived-owned: `abort-signal-derived-owned-effect`; listener writes: `abort-listener-writes-allowed`; disconnect: `abort-signal-derived-disconnected`
- outside a reaction: `abort-signal-outside-reaction` (code `get_abort_signal_outside_reaction`, 08-async requirement)

## Server (09-server.md)

- all five requirements: `server-scheduling-apis`; `getAbortSignal()` outside while a rendering waits (expected failures, Annex F): `server-abort-signal-outside-while-expression-waits`, `server-abort-signal-outside-after-handled-rejection`; `untrack` on the server, call shape: `untrack-call-shape`
- `flushSync(fn)` calling fn on the server: `n/a` (Annex E)

## Invariants (10-invariants.md)

Each invariant is covered by the tests of the requirements it restates (see coverage); tests written for the invariant itself:

- no-lost-updates: `derived-reconnect-conditional-read`, `derived-reconnect-guard-branch`, `derived-chain-reader-replaced`, `derived-untracked-read-does-not-reconnect`, `nested-pre-write-reruns-parent-during-commit`, `template-getter-write-new-branch`, and the expected failures listed in Annex F
- glitch-free, derived-value, memoization: `derived-unequal-paths-glitch-free`, `untrack-derived-read`, `derived-reconnect-*`
- update-order: `if-guard-check-order`, `effect-write-switches-else-if`, `nested-effect-destroy-order-on-write`
- no-spurious-reruns, equality-cutoff: `effect-write-unread-source-no-self-rerun`, `teardown-write-seen-by-rerun-no-extra-run`, `version-write-back-derived-cutoff`; the exception for a resumed owned effect: `derived-reconnect-owned-effect-no-change`
- termination, batching, flush-completeness, untracked, teardowns, inert, errors: see the requirements above

## svelte samples and signals tests reviewed

Samples of `packages/svelte/tests/runtime-runes/samples` in the scope of this chapter that 05-derived-effects did not port (see its FACETS.md), and tests of `packages/svelte/tests/signals/test.ts` with observable behavior:

- ported: `effect-flush-sync-if` -> `flushsync-in-effect-renders-if`; `effect-flush-sync-each` -> `flushsync-in-effect-renders-each`; `flush-sync-nested-view` -> `flushsync-nested-view-restored`; `flush-sync-no-scheduled` -> `write-after-flushsync-callback-microtask`; `flush-sync-inside-attachment` -> `flushsync-in-attachment-mounts-child`; `tick-timing` (skipped in the reference suite since sveltejs/svelte#15844, which added the experimental async branch of `tick()`: there an earlier async test sets the process-wide async flag, and `tick()` then waits for an animation frame or a timeout; this harness runs async tests in their own workers, so the test does not depend on order here) -> `tick-waits-for-cascading-effects`; `new-branch-reschedule`, `new-branch-reschedule-2` -> `template-getter-write-new-branch`, `template-getter-write-creates-effect`; `reactivity-refused-write` -> `derived-owned-reactive-classes-mutation-allowed`, `unsafe-mutation-in-derived-proxy-operations` (the reactive-class writes belong to 20-stdlib-reactivity); `guard-else-effect` -> `effect-write-switches-else-if`; `if-dependency-order` -> `if-guard-check-order`; `nested-effect-conflict` -> `nested-effect-destroy-order-on-write`; `abort-signal-derived-disconnected-while-running` -> `abort-signal-derived-run-in-progress-disconnect`; `1000-reading-derived-effects` -> `many-effects-reading-derived-mount`.
- signals tests ported: `bigint states update correctly` -> `equality-bigint`; `deriveds update upon reconnection #1`, `#2`, `#3` -> `derived-reconnect-conditional-read`, `derived-reconnect-guard-branch`, `derived-chain-reader-replaced`; `untracked derived reads inside effects do not reconnect disconnected dependencies` -> `derived-untracked-read-does-not-reconnect`; `a derived that throws on its first run re-runs when its dependencies change` -> `derived-error-first-run-recovers`; `$effect.root inside deriveds stay alive independently` -> covered by `effect-root-inside-effect-independent`; `nested commit retains latest block dependencies` -> `flushsync-nested-commit-block-dependencies`; `user effects scheduled during traversal retain tree order` (user-effect variant; the render-effect variant enables experimental async, 08-async) -> `traversal-internal-write-effect-order`; `derived when connected should add new dependency to its reaction even when read outside effect` -> `derived-read-outside-effect-before-flush-new-dependency`; `schedules rerun when updating deeply nested value` -> `update-depth-exceeded-nested-proxy`.
- covered by existing tests: `untracked-write-pre` (`nested-run-writes-invalidate-parent`), `abort-signal-derived-set-state` (`abort-listener-writes-allowed`), `effect-loop-*`, `effect-self-scheduling` (`effect-self-invalidation-bounded`, `update-depth-*`).
- not ported: signals tests that assert the internal graph (`reactions` lists, flags, `CONNECTED`, counts of internal work such as `does linear work` and `bounds diamond work`) are not observable; `if-dependency-order-2` belongs to 16-special-elements (`svelte:head`); `invalidate-effect` to 11-bindings; `abort-signal-derived-rerun-on-reconnect`, `abort-signal-derived-destroy`, `abort-signal-effect-destroyed-while-running`, `get-abort-signal`, `dependencyless-abort-signal` and the `async-*` samples to 08-async; `devtools-*` test internal hooks.

## Test isolation

Tests run one after another in a worker process, and the reference keeps the batches it has not finished in a process-wide list ([[sec-processbatch]], NOTE on batches left in the list). A batch left there changes how later, unrelated tests in the same worker behave (for example `20-stdlib-reactivity/fromstore-derived-read-untracked-first` never terminates, and `get-dynamic-derived` sees an extra evaluation). Each test of this chapter was run, in one worker, before a probe (a copy of that 20-stdlib test, in production and development mode); every development-mode runtime test of the suite was run before the development-mode probe.

- Tests whose flush ends with an exception (`effect-error-without-boundary`, `effect-error-without-boundary-microtask`, `user-effect-first-run-error-not-from-mount`, `tick-effect-error-without-boundary`, `update-depth-counts-nested-flushes`) and the expected failures `flushsync-after-self-invalidation` and `flushsync-in-traversal-write-not-dropped` write a source of the unfinished batch again at the end (in a `finally` for expected failures), which completes it; the probe passes after each of them.
- `flushsync-in-effect-keeps-pre-effects`, `flushsync-nested-pre-effect-not-lost`, `effect-write-by-nested-flush-after-read` and `nested-flush-later-derived-memo` leave a batch without writes (case 2 of the NOTE), which no public API can complete; they declare `isolate: true`, so the harness runs each of them in a worker process of its own (`tests/harness/README.md`).
- No development-mode test of the suite left a batch behind. Tests that depend on a clean runtime therefore run in development mode (`get-dynamic-derived`, `derived-disconnect-keeps-read-of-enclosing-run`), and the expected failure `derived-disconnect-keeps-read-of-enclosing-run` first checks that the runtime is clean (a normative memoization check), so that it fails whatever ran before it instead of turning into a stale entry.

## Mutation gaps (Annex G)

- `src/internal/client/runtime.js:340:5` (ConditionalFalse, triaged as a gap of `state.unsafe-mutation.local`): killed by `effect-owned-source-through-derived-no-rerun` (checked against the mutant).
- `src/internal/client/reactivity/batch.js:1450:4` (ConditionalFalse, not triaged): `nested-pre-write-reruns-parent-during-commit` was written for it but does not kill it; the status passed for a running effect scheduled during a commit does not change the outcome in the cases tried.
- the other survivors in the runtime modules of this chapter are async (`async.*`, 08-async), legacy (`legacy_pre_effect_reset`), `unmount` with outros (18-ssr-hydration), or triaged equivalent.

### reactivity.abort.same-run

- run again inside its own `flushSync()`: `abort-signal-nested-own-run`

### reactivity.abort.rerun

- overlapping runs: `abort-signal-nested-own-run`

### reactivity.abort.disconnect

- during its own run: `abort-signal-derived-disconnected-by-own-run` (expected failure, Annex F); owner destroyed afterwards: `derived-inert-after-abort-disconnect`

### reactivity.abort.listener-writes

- during the first run of an effect that has read the source: `abort-listener-write-first-run` (expected failure, Annex F)
