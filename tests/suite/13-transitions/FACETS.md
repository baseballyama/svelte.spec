# Facet checklist: 13-transitions

For each requirement of `spec/13-transitions`, the facets that apply and the tests that cover them. Test names are directories of this folder unless prefixed with another area. Facet kinds: **pos** basic positive case; **edge** boundary values and edge inputs; **neg** error/negative paths and near misses; **mode** client/server/hydrate, dev/prod, runes/legacy, experimental.async; **ctx** interaction with other constructs; **dyn** dynamic updates (initial, update, removal, re-insertion); **alg** algorithm branches with an observable effect.

Runtime tests run in client, server and hydrate mode unless their `modes` say otherwise; the server mode of every runtime test also checks that the directives produce no output (`transition.server`). Mode facets that are listed as covered "by default" refer to that.

Common n/a reasons:

- **no-server**: transitions and animations do not exist on the server (`transition.server`); the server mode of runtime tests checks only the absence of output.
- **no-hydrate-intro-option**: the harness calls `hydrate` with default options only, so `hydrate(..., { intro: true })` cannot be exercised at the top level (a nested `hydrate` would need server-rendered markup with implementation-defined hydration markers).
- **impl-defined**: the aspect is implementation-defined (Annex E, `spec/94-annex-e-implementation-defined/13-transitions.md`).
- **compile-only**: an early error is mode-independent except for legacy/runes, which is covered where meaningful.

## 01 The transition, in and out directives

### transition.syntax
- pos: directive-syntax-forms, directive-name-member-syntax
- edge (non-ASCII and hyphenated names, empty parts): name-unicode-and-empty-parts
- neg: see the early errors below
- mode (legacy): legacy-local-and-global, legacy-key-block; (dev/legacy server): server-ignored-legacy-svelte-element
- ctx (svelte:element): svelte-element-in-if, svelte-element-toggle, svelte-element-replace, animate-svelte-element-tag-change

### transition.name.missing
- neg (`transition:`): directive-missing-name; (`in:|global`): directive-missing-name-modifier; (`out:`): directive-missing-name-out
- near miss: directive-syntax-forms

### transition.value.invalid
- neg: directive-invalid-value-text, directive-invalid-value-empty, directive-invalid-value-mixed, directive-invalid-value-two-chunks; (unquoted `/`, `in:f=/>`): directive-invalid-value-slash
- near miss (quoted single expression, white space around `=`): directive-syntax-forms, fn-params-falsy (`"{'x'}"`)

### transition.duplicate
- neg (transition/transition, in/in, out/out, in after out): duplicate-transition, duplicate-in, duplicate-out, duplicate-in-after-out
- ctx (svelte:element): duplicate-svelte-element
- mode (legacy): legacy-duplicate
- near miss (in + out): directive-in-and-out

### transition.conflict
- neg (all four orders): conflict-in-transition, conflict-out-transition, conflict-transition-in, conflict-transition-out
- ctx (svelte:element): conflict-svelte-element
- mode (legacy): legacy-conflict
- near miss: directive-in-and-out

### transition.component
- neg (component, `in:`, svelte:component, svelte:self): on-component, on-component-in, on-svelte-component, on-svelte-self

### transition.await
- neg (async on): await-in-params; (async off, experimental_async): await-in-params-no-async
- near miss (await in a nested function): await-in-nested-function

### transition.direction
- pos: bidirectional-intro-outro, in-only, out-only
- alg (bidirectional reverses, in/out do not): reverse-intro-to-outro, inout-continue, inout-restart

### transition.modifier.global / transition.modifier.local
- pos: local-global-nested-if
- edge (unknown modifier, both modifiers, `|local` explicit): modifier-unknown, directive-syntax-forms, legacy-key-block
- mode (legacy default is local): legacy-local-and-global

### transition.name.member
- pos (`.`, `?.`): name-member, directive-name-member-syntax
- edge (non-ASCII part, hyphenated part, `$`/`_`/digits, empty parts): name-unicode-and-empty-parts
- n/a: names whose first part is not an IdentifierName (impl-defined)

### transition.name.lazy
- pos (reassigned variable): name-lazy
- ctx ($derived function): name-lazy-derived
- dyn (changing it while no transition is requested calls nothing): name-lazy-derived

### transition.params.lazy
- pos (evaluated at request with the values of that flush): params-lazy
- edge (unread `$derived` of a component being removed): outro-params-derived-unread
- mode (experimental.async, state declared after top-level await; client only, whether the hydrate intro option applies is impl-defined): async-params-after-await
- ctx (reads the element through its own bind:this): params-bind-this

### transition.params.bind-this
- pos (intro on mount, intro when a block adds the element): params-bind-this
- mode (hydrate: no intro by default, the binding is still assigned): params-bind-this
- n/a (outro): the binding was assigned when the element was created

### transition.server
- pos: server-ignored
- mode (legacy, dev, svelte:element, animate on svelte:element, undefined function references): server-ignored-legacy-svelte-element
- every runtime test: server mode checks no output by default

## 02 Transition functions

### transition.config.defaults
- pos (undefined, null, {}): config-defaults
- dyn (undefined first, an object later for a new element): config-undefined-then-object
- ctx (duration undefined in an each outro group): outro-each-group-nested-mixed
- n/a: non-callable css/tick/easing, negative or non-finite delay/duration (impl-defined)

### transition.fn.arguments
- pos (three kinds): fn-arguments
- ctx (deferred): deferred-direction
- edge (falsy params passed unchanged): fn-params-falsy

### transition.fn.params-default
- pos (absent, undefined, null): fn-params-default
- edge (0, false, '', NaN pass through): fn-params-default, fn-params-falsy

### transition.fn.untracked
- pos ($effect.tracking, no dependency on reads): fn-untracked
- dyn (intro and outro): fn-untracked-both-directions
- ctx (events dispatched untracked): events-custom-event

### transition.fn.error
- pos (transition function throws, intro and outro): fn-error
- neg (function reference evaluation throws; parameters expression throws, intro and outro): fn-error-reference-and-params
- alg (outro: the boundary enclosing the construct, not a boundary enclosing only the target): fn-error-outro-boundary

### transition.fn.timing
- pos (intro after insertion, outro while connected): fn-timing
- neg (not called for content created and removed with its enclosing block): fn-timing, local-nested-if-static, legacy-nested-each-local-dev, outro-local-not-direct-binding
- ctx (experimental.async, never-resolved content in a pending boundary): async-pending-never-shown (final state only; see report)

### transition.fn.reuse
- pos: fn-reuse-on-reversal
- ctx (deferred): deferred-config

### transition.fn.fresh
- pos: fn-fresh-after-intro
- dyn: params-lazy

### transition.fn.deferred
- pos (called in a microtask before flushSync returns, with direction): deferred-config
- edge (direction never "both"): deferred-direction
- alg (all transition functions of the flush run first): legacy-deferred-coordination
- alg (aborted before the deferred configuration runs, step 2.b.i; the transition function itself is called): deferred-outro-restored-same-flush

### transition.fn.deferred-each-run
- pos: deferred-config

## 03 Running a transition

### transition.run.delay
- pos (intro, outro): run-delay-intro, run-delay-outro, events-listeners
- ctx (css and tick, events): events-delay-css-and-tick
- edge (delay without duration, intro and outro): run-zero-duration-delayed-intro, run-zero-outro-variants; (outro aborted during its delay never starts): outro-aborted-during-delay
- edge (delay 0 starts at the clock time of the request; the point within the frame is impl-defined and not asserted): run-zero-outro-variants, reverse-eased-progress
- ctx (each with per-index delay): legacy-aborted-outro-in-each; (animation): animate-delay

### transition.run.intro-initial-state
- pos (css(0, 1) and tick(0, 1) during the delay): run-delay-intro, events-delay-css-and-tick
- neg (outro applies nothing during its delay): run-delay-outro, outro-aborted-during-delay; (intro that replaces a running outro applies neither css(0, 1) nor tick(0, 1)): reverse-delay-outro-to-intro
- edge (zero delay: initial state applied at once): run-css-and-tick, config-undefined-then-object; (zero duration): run-zero-duration-delayed-intro
- ctx (animation run): animate-delay

### transition.run.css
- pos: bidirectional-intro-outro, run-easing
- edge (empty css text, non-ASCII values): run-css-empty-and-unicode
- ctx (css and tick together): run-css-and-tick
- mode (dev): dev-mode-run; (experimental.async): async-mode-basic
- n/a: number of sampled keyframes (impl-defined)

### transition.run.css-upfront
- pos: run-css-upfront

### transition.run.easing
- pos: run-easing
- ctx (reversal starts from eased progress): reverse-eased-progress; (animation): animate-tick-easing

### transition.run.u
- pos: run-tick, run-easing
- mode (legacy): legacy-key-block

### transition.run.tick
- pos: run-tick
- edge (zero duration): run-zero-duration, run-zero-duration-delayed-intro
- ctx (css and tick): run-css-and-tick; mode (dev): dev-mode-run

### transition.run.fill
- pos (intro removes, outro keeps): run-fill
- edge (zero-duration outro keeps css(0, 1)): run-zero-outro-variants; (zero-duration intro removes): run-zero-duration-delayed-intro
- ctx (nested outro waits for an ancestor's longer outro): outro-nested-fill

### transition.run.zero
- pos: run-zero-duration, config-defaults
- alg (outro calls css(0, 1); intro does not): run-zero-duration
- dyn (resumed zero-duration outros are reset): run-zero-outro-variants

### transition.run.css-parse
- pos: run-css-parse
- edge (empty declaration ends parsing, white space, empty text, non-ASCII values): run-css-parse, run-css-empty-and-unicode
- n/a: values containing `:`, custom properties (impl-defined)

### transition.events
- pos: events-custom-event
- edge (no css, empty css): run-css-empty-and-unicode
- mode (legacy on: directive): legacy-events-on-directive

### transition.events.order
- pos: run-tick
- ctx (delay, css and tick): events-delay-css-and-tick

### transition.events.deactivated
- pos (intro reversed, outro reversed, out: aborted): reverse-intro-to-outro, reverse-outro-to-intro, inout-restart-intro
- mode (dev): dev-mode-run

### transition.events.handlers
- pos (attributes, addEventListener): events-custom-event, events-listeners
- mode (legacy on:, handler writes state): legacy-events-on-directive

### transition.reverse.intro-to-outro
- pos: reverse-intro-to-outro
- edge (eased progress): reverse-eased-progress; (reversed at progress 0, the outro has no duration): reverse-at-progress-zero
- ctx (snippet, slot, await, svelte:element): local-snippet-in-child-if, legacy-slot-content, await-branches-reverse, svelte-element-reverse
- mode (dev): dev-mode-run

### transition.reverse.outro-to-intro
- pos: reverse-outro-to-intro
- ctx (each in if, if in each, outer transition around each, svelte:element, slot): global-each-in-if-abort, global-if-in-each, local-each-in-reversed-outer, svelte-element-reverse, legacy-slot-outro-frozen
- dyn (content updated with state changed during the outro): reverse-outer-nested-each-update, legacy-slot-outro-frozen
- mode (experimental.async): async-mode-basic

### transition.reverse.delay
- pos (intro reversed into an outro): reverse-delay
- alg (outro reversed into an intro: no initial state during the delay, the outro keeps playing): reverse-delay-outro-to-intro

### transition.inout.continue
- pos: inout-continue
- ctx (each else fragment): legacy-each-else

### transition.inout.restart
- pos: inout-restart, inout-restart-intro
- edge (aborted before its delay elapsed): outro-aborted-during-delay; (aborted after the delays elapsed, unkeyed each): legacy-aborted-outro-in-each; (zero duration): run-zero-outro-variants; (deferred, before the deferred configuration ran): deferred-outro-restored-same-flush
- ctx (if/else switch back): outro-if-else-switch

## 04 Intros and outros

### transition.intro.global
- pos: local-global-nested-if, intro-mount-top-level
- ctx (if in each, each in if, else branch, await pending): global-if-in-each, global-each-in-if-abort, intro-global-else-on-mount, await-branches-reverse
- mode (legacy): legacy-local-and-global

### transition.intro.local
- pos: local-global-nested-if, bidirectional-intro-outro
- ctx (if, each, each else, key, await then/catch, component, member-expression component, snippet in a child, slot, svelte:element, descendant element, animate): local-each, legacy-each-else, local-key, legacy-key-block, local-await, local-await-catch, local-component-children, local-snippet-in-child-if, legacy-slot-content, svelte-element-in-if, local-descendant-element, animate-with-transitions; (else if clause): 09-control-flow/if-elseif-local-transition
- neg (block created with its enclosing block): local-nested-if-static, local-each, local-key, each-reorder-no-transition
- mode (legacy): legacy-local-and-global, legacy-key-block

### transition.intro.local.transparent
- pos (render tag, dynamic component, svelte:element, boundary): local-transparent, local-render-switch
- mode (dev): see dev-mode-run; (hmr): local-dynamic-component-hmr at level reference only, since the effect of `hmr` is implementation-defined (01-source-text, Annex E)

### transition.intro.mount-option
- pos (default true, false): intro-mount-top-level, intro-mount-option-false
- dyn (nested mount after the initial render with undefined, false, true): intro-nested-mount-option
- ctx (svelte:element, expected failure): intro-svelte-element-mount-false; (global intro in else branch): intro-global-else-on-mount
- n/a: IntrosEnabled after a synchronous nested mount (impl-defined)

### transition.intro.hydrate-option
- pos (default false): intro-mount-top-level, intro-global-else-on-mount
- ctx (svelte:element, expected failure): intro-svelte-element-hydrate
- n/a: `intro: true` for hydrate (no-hydrate-intro-option)

### transition.intro.after-mount
- pos: intro-mount-top-level, intro-mount-option-false

### transition.intro.async
- pos (mount with intro false: script await, template await, boundary pending snippet; intro true: local and global intros play): intro-async-mount-option
- mode (client mount default true, hydrate default false; script await and template await): intro-async-hydrate-default
- n/a: directives referring to bindings declared after a top-level await, and content that hydrate creates for a server-rendered pending snippet (impl-defined)

### transition.outro.wait
- pos: bidirectional-intro-outro, out-only, outro-wait-longest
- ctx (each, each else, descendant element, nested outros, component inside dynamic component, condition re-evaluated, if/else switch, global outros in nested blocks): local-each, legacy-each-else, local-descendant-element, outro-nested-fill, outro-local-in-dynamic-component, outro-compound-condition, outro-if-else-switch, outro-global-component-and-element
- dyn (items pushed during an outro): outro-each-remove-then-push
- mode (experimental.async, pending boundary): async-pending-never-shown, async-mode-basic

### transition.outro.immediate
- pos: outro-immediate, in-only
- ctx (in:-only content, teardown values): outro-in-only-teardown-values; (groups whose outros are all immediate): outro-each-group-nested-mixed, outro-each-group-resume-mixed
- mode (legacy + dev): legacy-nested-each-local-dev; (legacy binding update): outro-local-not-direct-binding

### transition.outro.local
- pos: local-global-nested-if, outro-immediate
- neg (not directly in the removed unit): stop-on-destroy, local-nested-if-static, legacy-nested-each-local-dev, outro-local-not-direct-binding, outro-global-component-and-element
- ctx: see transition.intro.local; (render tag switch): local-render-switch

### transition.outro.global
- pos: local-global-nested-if, outro-wait-longest
- ctx (key block in removed if, each in if): outro-global-key-in-removed-if, global-each-in-if-abort; (nested block in a child component, svelte:element in a nested block, with local counterparts that do not play): outro-global-component-and-element
- mode (legacy): legacy-local-and-global

### transition.outro.inert
- pos: outro-inert
- edge (inert when created is kept; elements recreated after the outro are not inert; in: only not inert): outro-inert-initial-true, outro-inert
- ctx (content not updated while paused): outro-paused-content-not-updated
- host: jsdom does not implement `inert`; these tests install an `inert` property that reflects the content attribute (`inert.js`), so they run in a host that implements it and do not depend on how the implementation sets it
- n/a: hosts without `inert` (impl-defined; not exercised)

### transition.outro.in-only
- pos: in-only, outro-immediate
- ctx (teardown, else branch): outro-in-only-teardown-values, intro-global-else-on-mount

### transition.outro.resume
- pos: reverse-outro-to-intro, inout-restart
- ctx (if/else, unkeyed each with delays, deferred outro, slot, outer transition around each, nested block updated on resume): outro-if-else-switch, legacy-aborted-outro-in-each, deferred-outro-restored-same-flush, legacy-slot-outro-frozen, reverse-outer-nested-each-update, outro-paused-content-not-updated; (if chains, key, keyed each): 09-control-flow/if-resume-outro-chain, 09-control-flow/key-resume-outro, 09-control-flow/each-keyed-resume-outro

### transition.outro.each-group
- pos: outro-each-group
- edge (durations 0, undefined, no transition, in nested groups): outro-each-group-nested-mixed
- dyn (push during an outro, clear then push): outro-each-remove-then-push

### transition.outro.each-group-resume
- pos: outro-each-group-resume
- ctx (values that the teardowns of the removed siblings see): outro-each-group-resume-teardown-view
- alg (finished item selected again while others still run: they stay until their outros finish; last running item selected again removes the finished siblings at once): outro-each-group-resume-mixed

### transition.outro.teardown-view
- pos: outro-teardown-view
- edge (derived cached for one teardown is not reused by another): outro-teardown-view-derived-cache
- dyn (teardown writes state): outro-teardown-write-state
- n/a: a source read by the torn-down `$effect` in its last run and written later by another batch (impl-defined; the reference suite's skipped sample effect-teardown-paused-old-value expects the old value, 5.59.2 gives the current one)

### transition.outro.resume-removed
- pos (if): nested-global-resume-no-resurrect; (each item): nested-global-resume-no-resurrect-each
- neg (its own construct selects it again): nested-global-resume-flipback

### transition.outro.nested-global-resume
- pos: nested-global-resume
- ctx (if, each): nested-global-resume-no-resurrect, nested-global-resume-no-resurrect-each

### transition.stop
- pos (enclosing block removes the content): stop-on-destroy
- ctx (unmount during an outro): stop-on-unmount; (svelte:element tag change during an intro): svelte-element-replace-during-intro

### transition.svelte-element.replace
- pos: svelte-element-replace
- alg (the element with the new name is still being removed: selected again, none is created): svelte-element-replace-reselect
- dyn (during an intro; later outro of the new element): svelte-element-replace-during-intro
- ctx (animate): animate-svelte-element-tag-change; (intros enabled again after a tag change): 16-special-elements/element-intro-on-tag-change

### transition.svelte-element.toggle
- pos: svelte-element-toggle
- dyn (toggled several times in one task, only the final value rendered): svelte-element-toggle-rapid; (null then another tag during the outro): svelte-element-reverse

### transition.svelte-element.reselect
- pos (null then the same tag during the outro keeps and reverses the element): svelte-element-reverse
- neg (another tag: the old element finishes its outro, a new one is created; same tag after the old element was removed: new element): svelte-element-reverse

## 05 The animate directive

### animate.syntax
- pos: animate-syntax
- ctx (svelte:element): animate-svelte-element, animate-svelte-element-tag-change
- edge (member names `a.b`, `a.b.c-d`, `a?.b` on a `$derived`, evaluated per animation): animate-name-member

### animate.placement
- neg (top level, nested element, nested block, siblings of each kind, component children): animate-top-level, animate-nested-element, animate-nested-block, animate-sibling-element, animate-sibling-expression, animate-sibling-snippet, animate-sibling-text, animate-in-component-children
- near miss (comments, const and declaration tags, white space, &nbsp;, inline white space): animate-placement-allowed-siblings, animate-inline-whitespace
- alg (order of checks): animate-duplicate-misplaced, animate-legacy-missing-key

### animate.missing-key
- neg: animate-missing-key, animate-missing-key-index, animate-else-missing-key
- mode (legacy, before the sibling count): animate-legacy-missing-key

### animate.duplicate
- neg: animate-duplicate; ctx (svelte:element): animate-duplicate-svelte-element
- alg (placement error wins): animate-duplicate-misplaced

### animate.component
- neg: animate-on-component, animate-on-svelte-component

### animate.name.missing
- neg: animate-missing-name, animate-missing-name-modifier

### animate.value.invalid
- neg: animate-invalid-value; (unquoted `/`): animate-invalid-value-slash

### animate.await
- neg: animate-await; near miss: animate-await-in-nested-function

### animate.else-fallback
- pos: animate-else-fallback; neg (body with two significant nodes): animate-else-fallback-body-count

### animate.run
- pos: animate-run
- ctx (svelte:element, with in/out transitions): animate-svelte-element, animate-svelte-element-tag-change, animate-with-transitions
- mode (legacy): animate-legacy
- dyn (second reorder after the first animation finished): animate-tick-easing

### animate.run.unchanged
- pos: animate-unchanged, animate-run
- neg (added and removed items not animated): animate-with-transitions

### animate.run.resumed
- pos: animate-resumed

### animate.params
- pos (undefined without value, evaluated at start): animate-run, animate-params
- edge (per-index parameters): animate-delay; mode (legacy): animate-legacy

### animate.play
- pos (css): animate-run; (tick, easing): animate-tick-easing
- edge (delay): animate-delay

### animate.no-events
- pos: animate-run (ported sample animate-no-transition-events)

### animate.abort
- pos: animate-abort

### animate.fix / animate.fix.positioned / animate.unfix
- pos: animate-fix, animate-fix-positioned
- dyn (not fixed at the last removal, but at an earlier one): animate-unfix-stale (expected failure: reference defect, Annex F)
- alg (measured after insertion): animate-fix-after-insert
- ctx (with an out transition): animate-with-transitions
- n/a: items with running Web Animations (impl-defined)

## Reference samples

Samples of the reference's own test suite (`packages/svelte/tests`) in the scope of this chapter, and where they are ported. "covered" means an existing test already specifies the same behavior.

### runtime-runes
- animate-no-transition-events: covered by animate-run
- async-branch-reintro: n/a (no transition; 08-async)
- async-effect-resume-no-rerun, async-effect-resume-no-rerun-pending, async-effect-resume-rerun-pending: n/a (whether resumed async effects re-run; 07-reactivity / 08-async; `fade` is 21-stdlib-motion)
- async-transition-blockers: async-params-after-await (client only; the hydrate case is impl-defined), intro-async-mount-option, intro-async-hydrate-default
- bind-this-order: params-bind-this
- directives-with-member-access: directive-name-member-syntax, name-member, animate-name-member
- each-updates-12, each-updates-13: 09-control-flow/each-unkeyed-resume-outro, 09-control-flow/each-keyed-resume-all-reordered (resume of an each outro group)
- effect-teardown-paused-old-value: n/a (skipped by the reference suite as a known bug; the value is impl-defined, see transition.outro.teardown-view)
- if-nested-template: outro-paused-content-not-updated
- async-transition-pending-boundary: async-pending-never-shown
- component-transition-hmr: local-dynamic-component-hmr (level reference)
- deferred-outro-restored: deferred-outro-restored-same-flush (custom deferred function instead of `crossfade`)
- dynamic-component-transition, dynamic-if-component-transition: outro-local-in-dynamic-component
- dynamic-element-transition: svelte-element-in-if
- dynamic-transition: name-lazy-derived
- effect-tracking-transition: fn-untracked-both-directions
- if-transition-inert: covered by inout-continue and run-fill (uses `fade`, 21-stdlib-motion)
- if-transition-undefined: config-undefined-then-object
- mount-intro-transition: intro-nested-mount-option
- transition-component: local-component-children
- transition-delayed, transition-delayed-events-css, transition-delayed-events-js: events-delay-css-and-tick
- transition-derived-uninitialized: outro-params-derived-unread
- transition-each, transition-each-2: outro-each-remove-then-push
- transition-each-3, transition-each-4: reverse-outer-nested-each-update (the effect order logged by -4 belongs to 05/07)
- transition-each-mixed-completion: outro-each-group-nested-mixed
- transition-each-mixed-duration: outro-each-group-resume-mixed
- transition-evaluation: params-lazy
- transition-global-nested-resume, -each, -flipback: nested-global-resume-no-resurrect, nested-global-resume-no-resurrect-each, nested-global-resume-flipback
- transition-if: outro-compound-condition
- transition-if-nested-access-property: outro-global-key-in-removed-if
- transition-if-nested-static: local-nested-if-static
- transition-intro-teardown-context: outro-in-only-teardown-values
- transition-outro-cleanup-write: outro-teardown-write-state
- transition-outro-teardown-context: covered by outro-teardown-view
- transition-outro-teardown-derived-cache: outro-teardown-view-derived-cache
- transition-snippet: local-snippet-in-child-if
- transition-static-subtree: local-descendant-element
- transition-zero-duration-outro: run-zero-outro-variants

### runtime-legacy
- animation-css, dynamic-element-animation: animate-svelte-element-tag-change (style transform), animate-run
- animation-flip, animation-flip-2: n/a (`svelte/animate` flip, 21-stdlib-motion; the DOM order is 09-control-flow)
- animation-js, animation-js-easing: animate-tick-easing
- animation-js-delay (skipped in the reference suite): animate-delay
- dynamic-element-animation-2: animate-svelte-element-tag-change
- attribute-boolean-inert: n/a (no transition; 02-markup)
- class-shortcut-with-transition: n/a (`slide`, 21-stdlib-motion; class directive in 14)
- bitmask-overflow-if, bitmask-overflow-if-2: n/a (no transition directive; 09-control-flow)
- component-transition: svelte-element-toggle-rapid; the reversal it does not reach is tested by svelte-element-reverse
- const-tag-if-else-outro: covered by run-zero-duration and outro-immediate
- dynamic-element-transition: svelte-element-replace-during-intro
- dynamic-component-nulled-out-intro, each-block-else-mount-or-intro, each-block-empty-outro, if-block-component-without-outro, if-block-compound-outro-no-dependencies, if-block-else-partial-outro, if-block-no-outro-else-with-outro, if-block-outro-computed-function, if-block-outro-nested-else, if-block-outro-unique-select-block-type, if-block-static-with-else-and-outros, if-block-static-with-elseif-else-and-outros, nested-transition-detach-if-false, nested-transition-if-block-not-remounted, transition-js-nested-each-keyed-2: n/a (no transition directive; 09-control-flow, 15-components)
- key-block-transition, key-block-transition-local: legacy-key-block
- key-block-transition-global: covered by local-global-nested-if and local-key
- nested-transition-detach-each: legacy-nested-each-local-dev
- transition-abort: global-each-in-if-abort
- transition-css-and-js: run-css-and-tick
- transition-css-deferred-removal: outro-nested-fill
- transition-css-duration: covered by reverse-intro-to-outro
- transition-css-iframe: n/a (elements in another document; the harness has one jsdom document per worker)
- transition-css-in-out-in, transition-css-in-out-in-with-param: covered by inout-continue and inout-restart (re-calling the out function after an aborted outro is impl-defined)
- transition-inert: outro-inert-initial-true
- transition-js-aborted-bidi, transition-js-if-block-bidi: covered by fn-reuse-on-reversal and reverse-outro-to-intro
- transition-js-aborted-intro-outro, transition-js-if-block-intro-outro: covered by inout-continue and inout-restart
- transition-js-aborted-outro: covered by inout-restart
- transition-js-aborted-outro-in-each: legacy-aborted-outro-in-each
- transition-js-args, transition-js-args-dynamic, transition-js-context, transition-js-initial, transition-js-parameterised, transition-js-parameterised-with-state: covered by run-tick, fn-arguments and params-lazy
- transition-js-await-block, transition-js-await-block-outros: await-branches-reverse
- transition-js-deferred, transition-js-deferred-b: legacy-deferred-coordination
- transition-js-deferred-option-direction, transition-js-option-direction: deferred-direction
- transition-js-delay, transition-js-delay-in-out, transition-js-nested-intro: covered by run-delay-intro, run-delay-outro and reverse-delay
- transition-js-destroyed-before-end: stop-on-unmount
- transition-js-dynamic-component: covered by local-transparent and local-render-switch
- transition-js-dynamic-if-block-bidi: legacy-slot-outro-frozen (content not updated during the outro), fn-reuse-on-reversal
- transition-js-each-block-intro, transition-js-each-block-keyed-intro, transition-js-each-block-intro-outro, transition-js-each-block-keyed-intro-outro, transition-js-each-block-outro, transition-js-each-block-keyed-outro: covered by local-each, global-if-in-each, outro-each-group and 09-control-flow/each-keyed-resume-outro
- transition-js-each-else-block-intro, -outro, -intro-outro: legacy-each-else
- transition-js-each-keyed-unchanged, transition-js-each-unchanged: each-reorder-no-transition
- transition-js-each-outro-cancelled: local-each-in-reversed-outer
- transition-js-events, transition-js-events-in-out: legacy-events-on-directive
- transition-js-if-block-in-each-block-bidi, -2, -3: global-if-in-each
- transition-js-if-block-intro, transition-js-if-block-outro-timeout: covered by run-tick and out-only
- transition-js-if-else-block-dynamic-outro, -not-dynamic-outro, -outro, transition-js-if-elseif-block-outro: outro-if-else-switch
- transition-js-if-else-block-intro, transition-js-intro-enabled-by-option: intro-global-else-on-mount
- transition-js-if-outro-unrelated-component-binding-update, -store-update: outro-local-not-direct-binding
- transition-js-intro-skipped-by-default, transition-js-intro-skipped-by-default-nested: covered by intro-mount-top-level (hydrate mode) and intro-mount-option-false
- transition-js-local, transition-js-local-and-global, transition-js-local-nested-if, transition-js-nested-if: legacy-local-and-global
- transition-js-local-nested-await, transition-js-nested-await: covered by local-await and local-global-nested-if
- transition-js-local-nested-component, transition-js-nested-component: local-component-children
- transition-js-local-nested-each, -each-keyed, transition-js-nested-each, -each-keyed, -each-delete: covered by local-each and global-each-in-if-abort
- transition-js-slot: legacy-slot-content
- transition-js-slot-2, -3, -4-cancelled, -5-cancelled-overflow, -6-spread-cancelled, -7-spread-cancelled-overflow, transition-js-slot-fallback: legacy-slot-outro-frozen

### validator
- animation-comment-siblings, animation-each-with-const, animation-each-with-declaration-tag: animate-placement-allowed-siblings
- animation-each-with-whitespace: animate-inline-whitespace
- animation-duplicate: animate-duplicate
- animation-not-in-each: animate-top-level
- animation-not-in-keyed-each: animate-legacy-missing-key
- animation-on-component: animate-on-component
- animation-siblings: animate-sibling-element
- transition-duplicate-in, -out, -transition: duplicate-in, duplicate-out, duplicate-transition, legacy-duplicate
- transition-duplicate-in-transition, -out-transition, -transition-in, -transition-out: conflict-in-transition, conflict-out-transition, conflict-transition-in, conflict-transition-out, legacy-conflict
- transition-on-component: on-component-in

### runtime-browser
- transition-nested-measure, transition-slide-hidden-parent: n/a (`slide`, 21-stdlib-motion; need real layout)

### server-side-rendering, hydration, compiler-errors, css
- no samples in the scope of this chapter
