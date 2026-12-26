# Facet checklist: 08-async

For each requirement of `spec/08-async`, the facets that apply and the tests that cover them, or `n/a` with the reason. Modes: `client`, `server`, `hydrate`; `dev` means `compileOptions.dev: true`. Facets that apply to every runtime requirement and are handled globally:

- **experimental.async off**: the runtime async mode is a property of the whole runtime instance and the suite shares one per process, so runtime behavior without the option cannot be tested (see `sec-async-runtime-mode`). The compile-time facets are covered under the `async.enable.*` requirements.
- **legacy mode**: async features are runes only. `legacy_await_invalid` is covered by `async.enable.runes-only`; runtime behavior in legacy components is n/a.
- **dev and prod**: runtime tests run in prod by default. Tests marked `dev` repeat behavior in development mode where the reference has dev-only code paths (warnings, `$inspect`, keyed each checks, `error-expression-recovery`).

## Enabling (`01-enabling.md`)

### async.enable.option
- basic, option true accepts: `compile-await-with-option`, `compile-await-with-option-module-derived`
- default false when omitted: `ce-tla-option-omitted`
- mode inference (no runes option) does not trigger the legacy error: `compile-await-without-runes-option`

### async.suspending.positions
- `this` of `svelte:element` on the server: ssr-svelte-element-await-tag, ssr-svelte-element-await-tag-dev (expected failure)
- expression tag: `expr-text-initial`, `expr-nullish-and-edge-values`
- attribute, class:, style:, spread, component prop, svelte:element this: `expr-in-attributes`, `expr-directive-with-spread`, `expr-attribute-reset-keeps-value`, `expr-component-prop-reset`, `expr-svelte-element-reset-keeps-tag`
- if / else-if / each / key / html: `expr-in-blocks`, `expr-each-reset-keeps-items`, `expr-each-keyed-reset-keeps-items`, `expr-key-block-identity`, `expr-html-tag-initial`, `expr-html-tag-reset-keeps-content`
- const tags (nested, destructured, in snippet/if/each/boundary/children): `expr-in-const-and-render`, `expr-const-chain`, `expr-if-branch-const`, `expr-children-snippet-const`
- render arguments: `expr-in-const-and-render`, `expr-render-tag-reset-keeps-content`
- each item / snippet bodies: `expr-in-each-item-and-snippet`, `expr-each-items-awaited`
- svelte:head title (runtime) and special-element attributes (compile): `head-await-expression`, `compile-await-special-element-positions`
- several attributes awaiting the same promise: `expr-multiple-attributes-same-derived` (dev)
- each key expression: n/a (left undefined by the spec, reference generates invalid code)

### async.enable.required-tla
- basic: `ce-tla-requires-option`
- nested in statements / `$state` argument: `ce-tla-nested-statement-requires-option`, `ce-tla-state-argument-requires-option`
- option omitted: `ce-tla-option-omitted`
- `for await` at top level: `ce-for-await-requires-option` (expected failure, see Annex F)

### async.enable.required-derived
- component: `ce-derived-requires-option`; nested inside the argument: `ce-derived-nested-requires-option`
- `.svelte.js` / `.svelte.ts` modules: `ce-module-derived-requires-option`, `ce-derived-requires-option-ts`

### async.enable.required-template
- one test per template position: `ce-template-requires-option` (tag), `ce-attribute-requires-option`, `ce-template-directive-requires-option` (class:), `ce-template-style-directive-requires-option`, `ce-template-spread-requires-option`, `ce-template-component-prop-requires-option`, `ce-template-svelte-element-requires-option`, `ce-template-if-requires-option`, `ce-template-else-if-requires-option`, `ce-template-each-requires-option`, `ce-template-key-requires-option`, `ce-template-html-requires-option`, `ce-template-const-requires-option`, `ce-template-render-requires-option`, `ce-template-head-title-requires-option`, `ce-special-element-attribute-requires-option`
- precedence over `illegal_await_expression` without the option: `ce-illegal-await-use-without-option`

### async.enable.order
- legacy template / legacy TLA without option: `ce-legacy-mode-without-option`, `ce-legacy-mode-tla-without-option`

### async.enable.runes-only
- template / TLA with `runes: false` compile option: `ce-legacy-mode`, `ce-legacy-mode-tla`, `ce-legacy-mode-option-runes-false`
- near miss (no runes option, await makes the component runes): `compile-await-without-runes-option`

### async.enable.illegal-directive
- one test per directive: `ce-illegal-await-use`, `ce-illegal-await-transition`, `ce-illegal-await-in`, `ce-illegal-await-out`, `ce-illegal-await-animate`, `ce-illegal-await-attach`
- function bindings: `ce-illegal-await-bind-getter`, `ce-illegal-await-bind-setter`, `ce-illegal-await-bind-async-arrow`
- near misses (await in nested function, function expression): `compile-await-in-directive-function`, `compile-await-in-bind-function-expression`, `compile-await-in-bind-nested-function`

### async.enable.non-suspending
- without / with the option: `compile-nonsuspending-await-without-option`, `compile-nonsuspending-await-with-option`
- template async functions: `compile-nonsuspending-await-in-template-function`
- `.svelte.js` module top-level await: `compile-nonsuspending-module-tla`
- `$props()` default and `$inspect` arguments: n/a (behavior undefined by the spec, see NOTE)

## Await expressions in the template (`02-async-expressions.md`)

### async.expr.value
- promise / non-promise / thenable: `expr-text-initial`, `expr-non-promise`, `expr-thenable`
- edge values (null, undefined, 0, '', NaN, non-ASCII; null/undefined in attributes): `expr-nullish-and-edge-values`
- nested and multiple awaits in one expression: `expr-nested-awaits`
- sync and async parts in the same text: `expr-sync-and-async-same-tag`
- all modes: the tests above run on client, server and hydrate

### async.expr.untaken-branch (added)
- evaluation observed directly (a log in the awaited function), rejection in an untaken branch is no error (client, server, hydrate):
  - if / else-if / else branches and else-if conditions after the selected branch: `expr-if-untaken-branch-not-evaluated`
  - const tags in untaken branches: `expr-if-branch-const`
  - each body for empty collection, else of non-empty each: `expr-each-untaken-body-not-evaluated`
- synchronous server read succeeds: `ssr-sync-render-untaken-branch`
- branch removed in the view of a later batch, still in the DOM (EF): `batch-view-removed-branch-not-evaluated`

### async.expr.concurrent
- client: `expr-concurrent`; server: `ssr-order-concurrent` (under `async.ssr.concurrent`)

### async.expr.update
- each position updates: `expr-in-attributes`, `expr-in-blocks`, `expr-in-const-and-render`, `expr-in-each-item-and-snippet`, `expr-key-block-identity`, `expr-nested-awaits`, `expr-thenable`
- after an error and reset: `error-expression-recovery` (dev)

### async.expr.destroyed
- resolve after destroy: `expr-destroyed-before-resolve`; reject after destroy: `expr-destroyed-before-reject`

### async.error.boundary
- template expression initial / update: `error-initial-boundary`, `error-expression-boundary`, `error-expression-recovery`
- block expression (if condition, each collection), initial with a pending snippet and on update: `error-block-expression-if`, `error-block-expression-each`, `error-block-expression-update`
- async derived, reset: `error-derived-boundary`, `error-derived-boundary-reset`
- script top-level await / throw after await / while pending: `error-initial-boundary`, `error-script-throw-after-await`, `error-script-pending-then-failed`
- nearest boundary (inner failed inside outer pending): `error-boundary-inner-failed-outer-pending`
- obsolete runs ignored, latest rejects first: `batch-obsolete-rejection-ignored`, `batch-later-rejection-first`
- in a fork, after commit: `fork-new-content-error-after-commit`
- server: covered by `async.ssr.error-failed`

### async.error.no-boundary
- initial: `abort-signal-after-await-code`; update: `error-no-boundary-on-update`; script step: `error-no-boundary-script`
- server: covered by `async.ssr.error-rejects`

### async.expr.await-block
- client/hydrate and server: `await-block-await-expression`, `ssr-await-block-await-expression`
- not pending work of a boundary (pending snippet not shown, `$effect.pending()` stays 0): `await-block-await-expression-in-boundary`

### async.expr.await-block-latest
- latest evaluation, before its batch is committed, and after a later open batch removed the block: `await-block-operand-shown-before-commit`
- no open batch, evaluations of two independent batches (EF): `await-block-operand-overlapping-batches`

### async.expr.context-restored
- template, derived, several segments: `expr-tracks-after-await`, `derived-tracks-after-await`, `expr-nested-awaits`

### async.expr.function-not-restored
- dev and prod: `expr-reactivity-loss`, `warn-reactivity-loss-prod`

### async.warn.reactivity-loss
- positive (dev): `expr-reactivity-loss`, `warn-reactivity-loss-nested-call` (once per run, two runs)
- at most once per run, several states read after the await in one run: `warn-reactivity-loss-once-per-run`
- negatives: untrack `expr-reactivity-loss-untracked-ok`; direct dependency `warn-reactivity-loss-direct-dependency`; unrelated reads while suspended `warn-reactivity-loss-not-after-run`; microtask updates `warn-reactivity-loss-microtask-update`; prod `warn-reactivity-loss-prod`
- server: n/a (development warning of the client runtime; the server does not re-evaluate)

### async.warn.reactivity-loss-ignore
- `expr-reactivity-loss-ignored`

### async.warn.reactivity-loss-for-await
- `expr-reactivity-loss-for-await`, `expr-reactivity-loss-for-await-iterator`, `expr-reactivity-loss-for-await-first-step`, `expr-reactivity-loss-for-await-module`
- body, `return` and after the loop: n/a (implementation-defined, Annex E)

### async.warn.reactivity-loss-for-await-ignore
- `expr-reactivity-loss-for-await-ignored`

## Async deriveds (`03-async-derived.md`)

### async.derived.value
- basic all modes: `derived-value`; destructured: `derived-destructured`; component constructor: `derived-component-constructor`
- in snippets/children, hydration: `hydrate-render-snippet-async-derived`, `hydrate-children-async-derived-prop`
- in a component created by an update: `batch-new-component-async-derived`
- `$inspect` (dev): `derived-inspect`

### async.derived.rerun
- `derived-value`, `derived-tracks-after-await`, `derived-destructured`, `derived-inspect`, `derived-in-step-module-function-update`, `error-derived-boundary-reset`, update while the first run is pending: `pending-update-during-first-render`

### async.derived.equal
- `derived-equal-value`; same key in a key block: `expr-key-block-identity`

### async.derived.independent
- `derived-sequential-creation`

### async.derived.in-step
- creation and update: `derived-in-step-module-function`, `derived-in-step-module-function-update`

### async.derived.orphan
- event handler, module top level, script without step: `derived-orphan`, `derived-orphan-module`, `derived-orphan-script-without-step`

### async.derived.server-module
- `derived-orphan-module` (server mode)

### async.warn.waterfall
- positive: `warn-await-waterfall` (expected failure, Annex F), `warn-await-waterfall-fork` (level diagnostic: `test()` reads `warnings`)
- negative (read at once, initial and update): `warn-await-waterfall-not-when-read`
- prod / server: n/a (development warning of the client runtime)

## Top-level await in the instance script (`04-script.md`)

### async.script.suspend
- basic order: `script-tla-order`, `script-steps-log-order`
- all modes: `script-tla-ssr`, `script-tla-then-if`, `script-tla-no-template-dependency`, `script-bindable-prop-after-await`
- directives, handlers, attachments and transitions waiting for the step: `script-step-blocks-action`, `script-step-blocks-handlers`, `script-step-blocks-attachment`, `script-step-blocks-transition`
- component created by an update: `batch-new-component-with-tla`; dynamic component from TLA: `derived-component-constructor`

### async.script.sequential
- `derived-sequential-creation`, `script-steps-log-order` (client and server)

### async.script.effects-after-await
- `$effect`: `script-tla-order`, `script-effects-before-and-after-await`; `$derived` and props after await: `script-tla-then-if`, `script-bindable-prop-after-await`; owning effect restored (observed through `fork_timing`): `error-no-boundary-script`

### async.script.context-restored
- `script-get-context-after-await`, `ssr-get-context-after-await`, nested suspending components (all modes): `script-context-across-nested-awaits`

### async.script.set-context
- client and server: `script-set-context-after-await`, `ssr-set-context-after-await`

### async.script.destroyed
- resolve after destroy: `script-destroyed-while-suspended`; reject after destroy: `script-destroyed-then-rejected`

### async.script.exports
- exports before and after the await, through `bind:this` after the script completed (all modes): `script-exports-after-await`
- exports before the first step available on the `mount` instance while the script is suspended; export after the await available once its step has run: `script-exports-before-first-step`

### async.script.function-context-lost
- `script-effect-orphan-after-await-in-function` (logs compared as a set: the order of a root-level `$effect` relative to later steps is not specified), catchable at the top-level await, after which the script continues: `script-effect-orphan-catchable`

## Synchronized updates (`05-synchronized-updates.md`)

### async.batch.wait
- sync content next to async: `batch-dependent-content-waits`, `batch-atomic-commit`, `batch-child-sync-updates-wait`, content outside a boundary reading the same state: `derived-in-step-module-function-update`
- each position kept while pending (attribute, svelte:element, render, html, prop, each, keyed each): `expr-attribute-reset-keeps-value`, `expr-svelte-element-reset-keeps-tag`, `expr-render-tag-reset-keeps-content`, `expr-html-tag-reset-keeps-content`, `expr-component-prop-reset`, `expr-each-reset-keeps-items`, `expr-each-keyed-reset-keeps-items`
- head: `head-await-expression`; eager state: `eager-state`, `eager-state-derived-comparison`

### async.batch.commit
- `batch-dependent-content-waits` and the reset tests above

### async.batch.atomic
- `batch-atomic-commit`, `batch-new-branch-waits`, `batch-each-items-await`, `batch-new-content-head`, `settled-multiple-expressions`, `batch-child-sync-updates-wait`

### async.batch.new-content
- if branch, each item, component with TLA, component with async derived, head of a new component, nested script awaits, never settling branch: `batch-new-branch-waits`, `batch-new-each-item-waits`, `batch-each-items-await`, `batch-new-component-with-tla`, `batch-new-component-async-derived`, `batch-new-content-head`, `effect-pending-nested-script-awaits`, `batch-never-settling-branch-removed`

### async.batch.effects
- `batch-effects-after-commit`, `$effect.pre` and `$effect` order: `derived-in-step-module-function-update`
- order of the effects of a component in a block when the root waited: `effect-order-child-in-block-root-waits` (expected failure, Annex F)

### async.batch.view
- includes the other writes of an earlier overlapping batch: `batch-view-includes-overlapping`; excludes the writes of an earlier batch that does not overlap: `batch-view-excludes-independent`
- the view of a chain of batches, and whether recorded run outcomes count as writes: n/a (implementation-defined, Annex E)

### async.batch.independent
- `batch-unrelated-update-applies`, `fork-commit-after-work-settled-sync`, with a pending run of the same expression in the earlier batch: `batch-independent-same-expression`, `batch-view-excludes-independent`, `abort-signal-rerun-independent-batch`

### async.batch.rebase
- the earlier batch evaluates the expression again after a later batch commits: `batch-independent-same-expression`, `batch-view-excludes-independent`

### async.batch.merge
- later batch without async work: `batch-merge-into-earlier` (effects wait too); with async work: `batch-view-includes-overlapping`, `batch-supersede-waits-earlier-work`; committed fork: `fork-commit-merged-into-earlier`

### async.batch.overlap
- `batch-resolve-in-order`, `batch-child-sync-updates-wait`, `eager-state-several-updates`; the exception for runs that requested an abort signal: `abort-signal-rerun-earlier-batch-waits`
- content created by the earlier batch (EF): `batch-new-content-commits-before-later`

### async.batch.supersede
- the merged changes wait for the other work of the earlier batch, not for the replaced run: `batch-supersede-waits-earlier-work`, `batch-view-includes-overlapping`, replaced by an aborting run: `abort-signal-rerun-earlier-batch-waits`
- `batch-resolve-out-of-order`, the other writes of the earlier batch are kept (MergeBatch): `batch-supersede-merged-writes-kept`, `batch-obsolete-rejection-ignored`, `batch-later-rejection-first`, `batch-never-settling-branch-removed`, `settled-superseded`, `settled-superseded-both-resolve`

### async.order.block-before-pre
- `order-block-before-pre`; the non-async branch is n/a (the runtime mode is per process)
- component created by the flush: `order-pre-before-block-in-created-component`

### async.eager.fork
- `eager-state-fork`

### async.settled.resolves
- `settled-after-commit`, `settled-after-dom` (called outside a component), `settled-multiple-expressions`

### async.settled.merged
- `settled-superseded`, `settled-superseded-both-resolve`, with other writes of the merged batch: `batch-supersede-merged-writes-kept`

### async.settled.idle
- `settled-no-work`

## Pending states (`06-pending.md`)

### async.initial.root-waits
- `expr-text-initial`, static parts before and after: `initial-root-waits-static`, script step without dependency: `script-tla-no-template-dependency`

### async.pending.initial
- expression, script, child script error, update while pending (`pending-update-during-first-render`), branch switched while pending (`pending-branch-switched-while-pending`), block expression rejecting (`error-block-expression-if`, `error-block-expression-each`), each items, sibling sync content, pending passed as attribute: `pending-not-for-updates`, `script-tla-order`, `error-script-pending-then-failed`, `pending-update-while-pending`, `batch-each-items-await`, `expr-sync-and-async-same-tag`, `hydrate-pending-snippet-attribute`, `error-boundary-inner-failed-outer-pending`
- component with a prop that depends on a script step: `pending-component-with-async-prop` (expected failure, Annex F)

### async.pending.only-if-pending
- `pending-not-shown-without-async`, effects run at once: `pending-no-async-effect-runs`, only an `{#await await ...}` block inside: `await-block-await-expression-in-boundary`

### async.pending.not-for-updates
- `pending-not-for-updates`, `batch-new-branch-waits`, `batch-new-component-with-tla`, and the reset tests of `async.batch.wait`

### async.pending.nearest
- `pending-nested-boundary`, `effect-pending-nested-without-pending-snippet`

### async.pending.destroyed-work
- `pending-destroyed-work-withdrawn`, stops counting for `$effect.pending()` (never settling promise): `pending-destroyed-work-effect-pending`, branch switched while the boundary is pending (withdrawn plus newly started work): `pending-branch-switched-while-pending`, with a transition: `pending-sibling-sync-effect-outro`, rejection after destroy: `expr-destroyed-before-reject`, never settling: `batch-never-settling-branch-removed`

### async.pending.effects-deferred
- `pending-effects-deferred`, `pending-sibling-sync-effect-outro`, `script-effects-before-and-after-await`
- `$effect.pre` is not deferred: `pending-effect-pre-not-deferred`

### async.effect-pending.count
- `effect-pending-count`, `effect-pending-nested-without-pending-snippet`, `effect-pending-nested-script-awaits`, `effect-pending-root-template`, withdrawn work: `pending-destroyed-work-effect-pending`, await block run not counted: `await-block-await-expression-in-boundary`

### async.effect-pending.reactive
- template, effect: `effect-pending-count`, `effect-pending-in-effect`, `effect-pending-root-template`

### async.effect-pending.root
- `effect-pending-in-effect`, `effect-pending-root-template`

## getAbortSignal() (`07-abort-signal.md`)

### async.abort.rerun
- async expression, effect, sync derived used by a block, `$derived.by` async function: `abort-signal-rerun`, `abort-signal-effect-rerun`, `abort-signal-fork` (if condition), `abort-signal-async-derived-by`
- same signal within one evaluation: `abort-signal-same-evaluation`
- run of an earlier batch included in the view aborted at once: `abort-signal-rerun-earlier-batch-waits`; not included, aborted only when its batch evaluates again: `abort-signal-rerun-independent-batch`
- failing rerun: `abort-signal-effect-destroyed-while-running`

### async.abort.discard-outcome
- `abort-signal-aborted-run-discarded`, the earlier batch waits for the replacing run of a later batch: `abort-signal-rerun-earlier-batch-waits`

### async.abort.fork-speculative / fork-discard / fork-commit
- synchronous if condition: `abort-signal-fork`
- async expression (preloading): run in a fork does not abort the current run, discard aborts the fork's run, commit of a settled fork aborts the replaced run: `abort-signal-fork-async-expression`
- another fork has evaluated the same derived: `abort-signal-fork-commit-other-fork` (expected failure, Annex F)

### async.abort.destroy
- `abort-signal-destroy`, effect without dependencies `abort-signal-effect-without-dependencies`, during a failing run `abort-signal-effect-destroyed-while-running`, derived (handler writes state) `abort-signal-derived-destroy-writes-state`
- content removed before it was shown (moment not asserted): `abort-signal-destroy-uncommitted-content`

### async.abort.effect
- `abort-signal-destroy`, `abort-signal-effect-rerun`, `abort-signal-same-evaluation`, `abort-signal-effect-without-dependencies`, `abort-signal-derived-destroy-writes-state`, `abort-signal-async-derived-by`

### async.abort.reason
- `abort-signal-rerun`, `abort-signal-async-derived-by`

### async.abort.outside-reaction
- event handler: `abort-signal-outside-reaction`; timer callback: `abort-signal-outside-reaction-timer`

### async.abort.after-await
- with and without boundary: `abort-signal-after-await`, `abort-signal-after-await-code`

### async.ssr.abort-signal / async.ssr.abort-signal-outside-render
- `ssr-abort-signal`, `ssr-abort-signal-outside-render`

## fork() (`08-fork.md`)

All fork tests are client only: `fork()` is unavailable on the server (`async.fork.server`), and a fork is created by user code after mount, so hydrate adds nothing over client.

### async.fork.speculative
- `fork-commit`, `fork-commit-twice-discard-after`, `fork-replaced-before-commit` (effects), `fork-outside-handler`, errors hidden until commit: `fork-new-content-error-after-commit`

### async.fork.reverted
- `fork-commit`, `fork-outside-handler`, restored writes: `fork-commit-restored-values`, child script runs in the fork: `fork-child-script-runs-once`
- synchronous deriveds of forked state read outside the fork: real update while the fork exists (`fork-reverted-derived-real-update`), derived first evaluated in discarded forks (`fork-reverted-derived-discarded`), stale cached derived evaluated in a discarded fork (`fork-reverted-derived-cached`), dependencies changed in the fork (`fork-reverted-derived-dependencies`)

### async.fork.commit
- `fork-commit`, `fork-commit-before-resolve`, work already settled (DOM updated before `commit()` returns): `fork-commit-after-work-settled-sync`, writes applied before `commit()` returns while work is pending: `fork-commit-applies-writes-sync`, `fork-child-script-runs-once`, `fork-new-content-error-after-commit`, fork merged into an earlier pending batch (DOM not updated when `commit()` returns): `fork-commit-merged-into-earlier`

### async.fork.commit-promise
- `fork-commit`, `fork-commit-before-resolve`, `fork-commit-unchanged-write`, `fork-outside-handler`

### async.fork.commit-order
- `fork-commit-later-write`, `fork-commit-superseded`

### async.fork.commit-superseded (added)
- all writes overwritten by a committed later batch: `fork-commit-superseded`; writes that change nothing: `fork-commit-unchanged-write`

### async.fork.commit-again / async.fork.discard-after-commit
- `fork-commit-twice-discard-after`

### async.fork.discard
- `fork-discard`, no more speculative work after discard: `fork-discard-no-more-work`, discard then new fork: `fork-replaced-before-commit`

### async.fork.commit-discarded
- `fork-discard`, `fork-discarded-error-code`

### async.fork.timing
- in an effect, nested, after unflushed changes: `fork-timing-in-effect`, `fork-timing-nested`, `fork-timing-pending-changes`; in a resumed script step: `error-no-boundary-script`

### async.fork.throws / async.fork.server
- `fork-callback-throws`, `ssr-fork-unavailable`

## Server rendering and hydration (`09-server.md`)

### async.ssr.concurrent / async.ssr.order
- `ssr-order-concurrent`; head content order: `ssr-head-title-order`; select values: `ssr-select-value-awaited`; onDestroy order: `ssr-destroy-order`

### async.ssr.await-render
- `ssr-await-render`, html tag, each items, untaken branches, children/snippet/boundary const tags, same-promise attributes: `expr-html-tag-initial`, `expr-each-items-awaited`, `expr-if-untaken-branch-not-evaluated`, `expr-each-untaken-body-not-evaluated`, `expr-children-snippet-const`, `expr-multiple-attributes-same-derived`, `hydrate-html-tag-and-text`, `ssr-pending-nullish`

### async.ssr.script
- async derived read by `this` of `svelte:element`: ssr-svelte-element-derived-tag, ssr-svelte-element-derived-tag-dev (expected failure)
- `script-tla-ssr`, `script-steps-log-order`, `script-context-across-nested-awaits`, `hydrate-script-tla-nested-blocks`, `ssr-get-context-after-await`, `ssr-set-context-after-await`

### async.ssr.pending
- `ssr-pending-snippet`, pending as attribute: `ssr-pending-attribute`, `hydrate-pending-snippet-attribute`; negative (`pending={null}`): `ssr-pending-nullish`

### async.ssr.sync-invalid
- expression, attribute, block, async derived, child component in a boundary without pending, script step: `ssr-sync-render-invalid`, `ssr-sync-render-invalid-attribute`, `ssr-sync-render-invalid-block`, `ssr-sync-render-invalid-derived`, `ssr-sync-render-invalid-nested`, `ssr-sync-render-invalid-script`
- negative (untaken branch): `ssr-sync-render-untaken-branch`

### async.ssr.sync-independent-step / async.ssr.sync-pending
- `ssr-sync-render-independent-script`, `ssr-sync-render-pending` (whole body compared with `htmlEqual`)

### async.ssr.effect-pending
- template, derived, inside boundary: `ssr-effect-pending-zero`, `ssr-effect-pending-in-derived-and-boundary`

### async.ssr.error-failed / async.ssr.error-rejects
- `ssr-boundary-failed`, rejection outside any boundary with transformError given: `ssr-error-rejects-without-boundary`

### async.hydrate.resolved
- `hydrate-await-expression`, element identity: `hydrate-elements-kept`, `hydrate-else-branch-kept` (no longer cited for `async.expr.untaken-branch`: its untaken branch has no observable evaluation); no mismatch with TLA and nested blocks, html tag, snippets, children, binding siblings: `hydrate-script-tla-nested-blocks`, `hydrate-html-tag-and-text`, `hydrate-render-snippet-async-derived`, `hydrate-children-async-derived-prop`, `hydrate-async-sibling-of-binding`, `expr-html-tag-initial`

### async.hydrate.pending
- `hydrate-pending-snippet`, `hydrate-pending-snippet-attribute`

## Ported reference samples

From `packages/svelte/tests/runtime-runes/samples` (rewritten in the harness format): async-attribute, async-svelte-element, async-render-tag, async-key, async-class-directive, async-const, async-dynamic-component (without `svelte:component`), async-error-in-script, async-top-level-error-nested, async-boundary-reset, async-error-recovery, async-unresolved-promise, async-derived-destructured, async-if-after-await-in-script, async-static-derived-after-await, async-reactivity-loss-no-false-positive-1/2/4, async-reactivity-loss-async-after-sync, dependencyless-abort-signal, get-abort-signal, async-settled-after-dom, async-settled-discard, async-state-eager, async-state-eager-if, async-effect-pending-nested, async-no-pending-await-in-script, async-component-exports, async-set-context, async-effect-orphan, async-derived-module, async-prop, async-bindable-prop, async-head-title-1, async-top-level-in-if, async-nested-top-level, async-effect-after-await, effect-in-pending-boundary, async-boundary-update-while-pending, async-later-promise-fails-first, async-transition-pending-boundary, async-child-effect, async-fork-commit-empty, async-commit-discards-earlier-forks (simplified), async-fork-write-back, async-fork-resolves-promise, async-fork-error-in-init, async-fork-failure-escapes, async-fork-discard-no-restart, async-fork-update-same-state, async-fork-if, async-if-hydration, async-hydrate-html-tag, async-render-hydration, async-render-component-hydration, async-hydration-binding, async-each, async-each-keyed (without the duplicate-key message), async-if-else, async-each-await-item, async-template-async-sync-mixed, async-derived-in-if, async-abort-signal-fork-commit-and-discard, abort-signal-effect-destroyed-while-running, abort-signal-derived-destroy, async-action-blockers, async-event-handler-blockers, async-attach-blockers, async-transition-blockers, async-derived-inspect, async-ondestroy-ordering (server), async-block-reject-during-init, async-error-in-block-expression, async-block-destroy-during-init, async-update-during-first-render, fork-derived-value, fork-derived-uncached-1, fork-derived-uncached-2 (subset of uncached-1, both in `fork-reverted-derived-discarded`), fork-derived-uncached-3, fork-derived-dependency-rollback.

From `packages/svelte/tests/server-side-rendering/samples`: async-children, async-directive-with-spreading, async-each-fallback-hoisting, async-each-hoisting, async-head-multiple-title-order-preserved, async-html-tag, async-if-alternate-hoisting, async-if-const, async-if-hoisting, async-multiple-attrs, async-nullish-pending-snippet, async-option-implicit-simple-value, async-select-value-component, async-select-value-implicit-value, async-snippet, async-svelte-boundary, boundary-pending-prop-async, each-body-async, async-context-throws-after-await (already covered by `ssr-set-context-after-await`). From `hydration/samples`: boundary-pending-attribute.

Not ported, with the reason:

- The large set of multi-batch regression samples (`async-stale-derived-*`, `async-overlap-multiple-*`, `async-merge-*`, `async-resume-*`, `async-state-new-branch-*`, `async-dont-rebase-*`, `async-commit-stale-reader-*`, `async-derived-assign-*`, `async-pending-boundary-*`, most `async-fork-*` and `async-abort-signal-*` variants, but not the samples named in the ported list above, which test specified facets): they pin interleavings of several pending batches, merges and views that the spec states only in general terms (`sec-commitbatch`, `async.batch.supersede`, `async.abort.*`). Porting them would turn reference internals into requirements; they are candidates for a later, finer specification of batch merging.
- Samples that assert implementation-defined output: error or warning messages (`async-abort-signal-after-await-error`, the duplicate-key part of `async-each-keyed`, `get-abort-signal` reason name and message), stack traces, generated code (`async-transform-empty-statements`, `async-inspect-build`), `svelte:component` (deprecated in runes mode).
- Samples owned by other chapters: `{#await}` block behavior (`await-*`, `error-boundary-await*`, 09-control-flow), stores (`async-store-*`, `store-async-first-value`), bindings while focused (`async-binding-update-while-focused*`), `$state.eager` details beyond `sec-async-eager` (04-state), `{@debug}` (10-template-tags), custom elements (`async-custom-element-attribute`).
- Samples whose server/client difference cannot be set up by the harness (different `props` for server and hydrate: `async-hydration-attribute-unchanged`, `async-hydration-pending-boundary-state`); the observable part (no mismatch, elements kept) is covered by `hydrate-elements-kept`.
