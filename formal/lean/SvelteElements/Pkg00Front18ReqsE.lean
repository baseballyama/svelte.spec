/-
  Annex D.12 (SvelteElements), work package 00-front-18: requirements of clauses about other features that
  constrain an export by its name, such as `$effect.tracking()` inside `untrack`, or what has
  happened when `flushSync()` returns (conformance.runtime.exports). As in the other files, each
  definition is the conjunction of the theorems that prove the requirement.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-pkg-00-front-18).
-/
import SvelteElements.Pkg00Front18Req
import SvelteAsync.Pkg16SpecialElements12Timing
import SvelteElements.CEIntDoc
import SvelteElements.ExtComposeProofs
import SvelteElements.Pkg19CustomElements05Fallback
import SvelteElements.Pkg19CustomElements05Reqs
import SvelteElements.Pkg19CustomElements06Reqs
import SvelteReactivity.Pkg04State06Unsafe
import SvelteReactivity.Pkg05DerivedEffects06Observed
import SvelteReactivity.Pkg05DerivedEffects06Rounds
import SvelteReactivity.Pkg05DerivedEffects07Reqs
import SvelteReactivity.Pkg05DerivedEffects07Rerun
import SvelteReactivity.Pkg07Reactivity01Inv
import SvelteReactivity.Pkg07Reactivity01Reqs
import SvelteReactivity.Pkg07Reactivity02Reqs
import SvelteReactivity.Pkg07Reactivity06Path
import SvelteReactivity.Pkg07Reactivity06Reqs
import SvelteReactivity.Pkg07Reactivity06Sched
import SvelteReactivity.Pkg07Reactivity07Eager
import SvelteReactivity.Pkg07Reactivity09Check
import SvelteReactivity.Pkg07Reactivity11Records
import SvelteReactivity.Pkg07Reactivity11Reqs
import SvelteReactivity.Pkg07Reactivity11Starts
import SvelteReactivity.Pkg07Reactivity11Undone
import SvelteReactivity.Rows46Track
import SvelteReactivity.StateIntMut
import SvelteReactivity.StateIntRunes
import SvelteRender.Pkg01SourceText05Theorems
import SvelteRender.Pkg09ControlFlow07Chain
import SvelteRender.Pkg09ControlFlow07Reqs
import SvelteRender.Pkg12Events01Reqs
import SvelteRender.Pkg12Events01Stop
import SvelteRender.Pkg12Events05Reqs
import SvelteRender.Pkg13Transitions03Reqs
import SvelteRender.Pkg13Transitions10Reqs
import SvelteRender.Pkg16SpecialElements06Examples
import SvelteRender.Pkg16SpecialElements06Reqs
import SvelteRender.Pkg16SpecialElements06Shown
import SvelteRender.Pkg16SpecialElements11Paths
import SvelteRender.Pkg16SpecialElements11Reqs
import SvelteRender.Pkg16SpecialElements11Throws
import SvelteRender.Pkg16SpecialElements11Walks
import SvelteSSR.Pkg00Front15Parse
import SvelteSSR.Pkg00Front15Profile
import SvelteSSR.Pkg00Front15Total
import SvelteSSR.Pkg08Async10Thm
import SvelteSSR.Pkg16SpecialElements14Hydrate
import SvelteSSR.Pkg19CustomElements08Slots

namespace SvelteElements.Pkg00Front18.Reqs

/-- **source.interface.default-export** (sec-component-module-exports): The default export of the component
    module MUST be the **component**: a value that, given to `mount` or `hydrate` of `svelte` (client target) or
    to `render` of `svelte/server` (server target), creates a component instance (sec-components, sec-ssr). The
    ... -/
def source_interface_default_export : Req := .of "source.interface.default-export"
    (And.intro @SvelteRender.Pkg01SourceText05.default_is_component
    (And.intro @SvelteRender.Pkg01SourceText05.default_same
    (And.intro @SvelteRender.Pkg01SourceText05.mount_creates
    (And.intro @SvelteRender.Pkg01SourceText05.render_creates
    @SvelteRender.Pkg01SourceText05.mount_shows))))

/-- **conformance.profile.ssr** (sec-conformance-profiles): An implementation that claims the ssr profile
    MUST produce, from `render(component, options)` of `svelte/server`, an object whose `body` is the HTML this
    document specifies for the component and whose `head` is the HTML of its `<svelte:head>` content. -/
def conformance_profile_ssr : Req := .of "conformance.profile.ssr"
    (And.intro @SvelteSSR.Pkg00Front15.render_profile
    (And.intro @SvelteSSR.Pkg00Front15.render_total
    (And.intro @SvelteSSR.Pkg00Front15.render_throws
    (And.intro @SvelteSSR.Pkg00Front15.render_await_invalid
    (And.intro @SvelteSSR.Pkg00Front15.render_error
    (And.intro @SvelteSSR.Pkg00Front15.spec_det
    (And.intro @SvelteSSR.Pkg00Front15.render_outcome
    (And.intro @SvelteSSR.Pkg00Front15.Is.parse_body
    @SvelteSSR.Pkg00Front15.Is.parse_head))))))))

/-- **ce.compile.accessors** (sec-custom-element-accessors): The object returned by `mount` or `hydrate` for
    a custom element component (and the instance created by a host, sec-custom-element-lifecycle) MUST have, for
    each declared prop, an enumerable accessor property with the prop's name. Its getter returns the ... -/
def ce_compile_accessors : Req := .of "ce.compile.accessors"
    (And.intro @SvelteElements.Pkg19CustomElements05.accessors
    (And.intro @SvelteElements.Pkg19CustomElements05.accessors_custom_only
    (And.intro @SvelteElements.Pkg19CustomElements05.mount_get
    @SvelteElements.Pkg19CustomElements05.accessor_parent)))

/-- **ce.compile.accessor-sync** (sec-custom-element-accessors): Setting such an accessor property MUST
    update the prop and then perform Flush() (sec-flush): when the assignment returns, the DOM and the effects
    that depend on the prop have been updated. -/
def ce_compile_accessor_sync : Req := .of "ce.compile.accessor-sync"
    (And.intro @SvelteElements.Pkg19CustomElements05.accessor_sync
    @SvelteElements.Pkg19CustomElements05.accessor_ok)

/-- **ce.compile.accessor-fallback** (sec-custom-element-accessors): In runes mode, setting such an accessor
    property to undefined MUST assign to the prop the fallback value that reading it would yield if the parent
    had passed undefined (sec-fallbackvalue). This is an assignment (sec-writepropreference): while the props
    object ... -/
def ce_compile_accessor_fallback : Req := .of "ce.compile.accessor-fallback"
    (And.intro @SvelteElements.Pkg19CustomElements05.accessor_fallback
    (And.intro @SvelteElements.Pkg19CustomElements05.reachF_inv
    @SvelteElements.Pkg19CustomElements05.valOf_changeFallbacks))

/-- **ce.compile.accessor-legacy-undefined** (sec-custom-element-accessors): In legacy mode, setting such an
    accessor property to undefined MUST set the prop to undefined: the initializer of an `export let`
    declaration is not used again (sec-annex-b-legacy). -/
def ce_compile_accessor_legacy_undefined : Req := .of "ce.compile.accessor-legacy-undefined"
    @SvelteElements.Pkg19CustomElements05.accessor_legacy_undefined

/-- **source.interface.module-exports-not-instance** (sec-component-module-exports): The exports of the
    module script MUST NOT be properties of the instance exports object of a component instance. -/
def source_interface_module_exports_not_instance : Req := .of "source.interface.module-exports-not-instance"
    (And.intro @SvelteRender.Pkg01SourceText05.module_exports_not_instance
    @SvelteRender.Pkg01SourceText05.mem_instanceExports)

/-- **ce.slot.regular-instance** (sec-createslotsnippet): When a custom element component is instantiated as
    an ordinary component (with `mount`, `hydrate`, `render` or as a child component), its `slot` elements MUST
    behave as in a component that is not a custom element component: no native `slot` element is ... -/
def ce_slot_regular_instance : Req := .of "ce.slot.regular-instance"
    (And.intro @SvelteSSR.Pkg19CustomElements08.run_modules
    (And.intro @SvelteSSR.Pkg19CustomElements08.mount_ordinary
    (And.intro @SvelteSSR.Pkg19CustomElements08.hydrate_ordinary
    (And.intro @SvelteSSR.Pkg19CustomElements08.render_ordinary
    (And.intro @SvelteSSR.Pkg19CustomElements08.no_native_slot
    (And.intro @SvelteSSR.Pkg19CustomElements08.comp_instance
    (And.intro @SvelteSSR.Pkg19CustomElements08.slot_fallback
    (And.intro @SvelteSSR.Pkg19CustomElements08.slot_content
    (And.intro @SvelteSSR.Pkg19CustomElements08.slot_snippet
    @SvelteSSR.Pkg19CustomElements08.hosted_slot)))))))))

/-- **svelte-boundary.catch.render** (sec-svelte-boundary-client-requirements): An exception thrown while
    the content of a boundary is created (by a template expression, by a block, by the script of a component
    instantiated in the content, or by a nested element) MUST be handled by the nearest enclosing boundary that
    is able to handle ... -/
def svelte_boundary_catch_render : Req := .of "svelte-boundary.catch.render"
    (And.intro @SvelteRender.Pkg16SpecialElements11.catch_render
    (And.intro @SvelteRender.Pkg16SpecialElements11.CrL.fails
    (And.intro @SvelteRender.Pkg16SpecialElements11.CrL.up
    (And.intro @SvelteRender.Pkg16SpecialElements11.create_text
    (And.intro @SvelteRender.Pkg16SpecialElements11.create_block
    (And.intro @SvelteRender.Pkg16SpecialElements11.create_script
    (And.intro @SvelteRender.Pkg16SpecialElements11.create_pre
    @SvelteRender.Pkg16SpecialElements11.mount_handled)))))))

/-- **svelte-boundary.hydrate.pending** (sec-svelte-boundary-hydration): When the server rendered the
    `pending` snippet of a boundary, hydration MUST hydrate the `pending` snippet and then, before the next
    `flushSync()` returns or in a microtask, create the content and replace the `pending` snippet with it once
    the content has no ... -/
def svelte_boundary_hydrate_pending : Req := .of "svelte-boundary.hydrate.pending"
    (And.intro @SvelteSSR.Pkg16SpecialElements14.claim_pending
    (And.intro @SvelteSSR.Pkg16SpecialElements14.claim_old
    (And.intro @SvelteSSR.Pkg16SpecialElements14.load_step
    (And.intro @SvelteSSR.Pkg16SpecialElements14.apart_step
    (And.intro @SvelteSSR.Pkg16SpecialElements14.pending_ready
    (And.intro @SvelteSSR.Pkg16SpecialElements14.pending_shown
    (And.intro @SvelteSSR.Pkg16SpecialElements14.settle_idle
    (And.intro @SvelteSSR.Pkg16SpecialElements14.mk_ready
    (And.intro @SvelteSSR.Pkg08Async10.hydrate_snippet
    (And.intro @SvelteSSR.Pkg08Async10.hydrate_pending
    @SvelteSSR.Pkg08Async10.can_finish))))))))))

/-- **svelte-head.title.client-several** (sec-instantiatetitleelement): When a mount, a hydration or a flush
    instantiates several title elements (in one `svelte:head`, in blocks, or in the `svelte:head` of several
    components), the effects of step 1 MUST first run in the order in which the title elements are instantiated,
    which ... -/
def svelte_head_title_client_several : Req := .of "svelte-head.title.client-several"
    (And.intro @SvelteRender.Pkg16SpecialElements06.title_mount
    (And.intro @SvelteRender.Pkg16SpecialElements06.title_mount_clean
    (And.intro @SvelteRender.Pkg16SpecialElements06.first_runs
    (And.intro @SvelteRender.Pkg16SpecialElements06.first_runs_pending
    (And.intro @SvelteRender.Pkg16SpecialElements06.first_runs_new
    (And.intro @SvelteRender.Pkg16SpecialElements06.title_shown
    (And.intro @SvelteRender.Pkg16SpecialElements06.title_updated
    (And.intro @SvelteRender.Pkg16SpecialElements06.Ex.late_order
    @SvelteRender.Pkg16SpecialElements06.Ex.other_tree_last))))))))

/-- **svelte-boundary.timing** (sec-svelte-boundary-client-requirements): On the client, `onerror` and the
    rendering of the `failed` snippet MUST happen before the next `flushSync()` returns, or in a microtask,
    whichever comes first, after the exception was thrown; they MUST NOT happen synchronously during the throw.
    -/
def svelte_boundary_timing : Req := .of "svelte-boundary.timing"
    (And.intro @SvelteAsync.Pkg16SpecialElements12.step_handles
    (And.intro @SvelteAsync.Pkg16SpecialElements12.not_during_throw
    (And.intro @SvelteAsync.Pkg16SpecialElements12.not_during_mount
    (And.intro @SvelteAsync.Pkg16SpecialElements12.flush_handles
    (And.intro @SvelteAsync.Pkg16SpecialElements12.queued_handled
    (And.intro @SvelteAsync.Pkg16SpecialElements12.flush_tasks
    @SvelteAsync.Pkg16SpecialElements12.flush_run))))))

/-- **svelte-boundary.no-handler-update** (sec-svelte-boundary-client-requirements): When an exception
    thrown by an update of the content of a boundary that has neither `onerror` nor `failed` propagates (out of
    `flushSync()`, for example), the content of the boundary MUST NOT be removed: it stays in the DOM as it was
    before the failing update. -/
def svelte_boundary_no_handler_update : Req := .of "svelte-boundary.no-handler-update"
    (And.intro @SvelteRender.Pkg16SpecialElements11.no_handler_keeps
    (And.intro @SvelteRender.Pkg16SpecialElements11.no_handler_update
    (And.intro @SvelteRender.Pkg16SpecialElements11.settle_throws
    (And.intro @SvelteRender.Pkg16SpecialElements11.stepL_cut
    (And.intro @SvelteRender.Pkg16SpecialElements11.CutL.doc
    (And.intro @SvelteRender.Pkg16SpecialElements11.Cut.boundary
    @SvelteRender.Pkg16SpecialElements11.DCut.eq))))))

/-- **effect.order.rounds** (sec-effect-ordering): User effects created during phase 2 of a round of a
    flush, and effects invalidated by writes in user effects, MUST run in a later round of the same flush
    (before `flushSync()` returns), after all user effects of the current round. This does not cover a user ...
    -/
def effect_order_rounds : Req := .of "effect.order.rounds"
    (And.intro @SvelteReactivity.Pkg05DerivedEffects06.order_rounds
    (And.intro @SvelteReactivity.Pkg05DerivedEffects06.scheduled_runs_later
    (And.intro @SvelteReactivity.Pkg05DerivedEffects06.set_newer
    (And.intro @SvelteReactivity.Pkg05DerivedEffects06.created_not_run
    @SvelteReactivity.Pkg05DerivedEffects06.rounds_inv))))

/-- **effect.timing.microtask** (sec-effects-requirements): Writing to a dependency of an effect MUST NOT
    run the effect synchronously. The effect re-runs in a flush that the implementation schedules in a
    microtask, or earlier if `flushSync()` is called. -/
def effect_timing_microtask : Req := .of "effect.timing.microtask"
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.run_in_flush
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.ran_of_call
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.write_runs_nothing
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.change_schedules
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.write_schedules
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.reach_live
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.job_settles
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.drained_settled
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.flushSync_settles
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.write_queues
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.armed_kept
    @SvelteReactivity.Pkg05DerivedEffects07.reruns)))))))))))

/-- **transition.fn.deferred** (sec-transition-deferred): When the configuration is callable, the
    implementation MUST call it, in a microtask after the transition is requested (and before the `flushSync()`
    that requested it returns, sec-flush), with a single argument: an object whose `direction` property is
    `"in"` ... -/
def transition_fn_deferred : Req := .of "transition.fn.deferred"
    (And.intro @SvelteRender.Pkg13Transitions03.fn_deferred
    (And.intro @SvelteRender.Pkg13Transitions03.deferred_each_run
    @SvelteRender.Pkg13Transitions03.ndef_count))

/-- **animate.run** (sec-applyanimation): When the items of an animated each block are reordered, the
    animation function MUST be called, after the DOM has been updated and before the `flushSync()` that
    performed the update returns, for each item that existed before the update, is still present, and ... -/
def animate_run : Req := .of "animate.run"
    (And.intro @SvelteRender.Pkg13Transitions10.animate_run
    (And.intro @SvelteRender.Pkg13Transitions10.animate_document
    @SvelteRender.Pkg13Transitions10.animate_only_flush))

/-- **event.managed.pointer-timing** (sec-event-delegation-requirements): A managed listener for a
    `pointer`, `touch` or `wheel` event type MUST be added no later than the next microtask checkpoint or the
    end of the next Flush after AddManagedListener (for an event attribute of an element, also before the
    actions and attachments of ... -/
def event_managed_pointer_timing : Req := .of "event.managed.pointer-timing"
    (And.intro @SvelteRender.Pkg12Events05.listener_added
    (And.intro @SvelteRender.Pkg12Events05.on_reached
    (And.intro @SvelteRender.Pkg12Events05.removed_never
    (And.intro @SvelteRender.Pkg12Events05.only_delayed
    (And.intro @SvelteRender.Pkg12Events05.before_actions
    @SvelteRender.Pkg12Events05.teardown_media)))))

/-- **batch.microtask** (sec-microtask-flush): When a write is made while no batch exists and no flush is in
    progress, the implementation MUST queue a microtask (with the semantics of the ECMAScript `queueMicrotask`)
    that flushes the batch, unless the batch has been flushed by then (for example by ... -/
def batch_microtask : Req := .of "batch.microtask"
    (And.intro @SvelteReactivity.Pkg07Reactivity01.reach_inv
    (And.intro @SvelteReactivity.Pkg07Reactivity01.write_queues
    (And.intro @SvelteReactivity.Pkg07Reactivity01.batch_queued
    (And.intro @SvelteReactivity.Pkg07Reactivity01.no_run_before_flush
    @SvelteReactivity.Pkg07Reactivity01.batch_flushed))))

/-- **state.unsafe-mutation.derived** (sec-state-unsafe-mutation): Assigning a state variable that was not
    created during the current evaluation of a derived, from inside that evaluation and outside `untrack`, MUST
    throw a runtime error with code `state_unsafe_mutation`. -/
def state_unsafe_mutation_derived : Req := .of "state.unsafe-mutation.derived"
    (And.intro @SvelteReactivity.StateExt.unsafe_var
    (And.intro @SvelteReactivity.StateExt.startRun_guarded
    (And.intro @SvelteReactivity.StateExt.Rows46.tracks_startRun
    (And.intro @SvelteReactivity.StateExt.guarded_same
    @SvelteReactivity.StateExt.Rows46.Tracks.same))))

/-- **state.unsafe-mutation.proxy** (sec-state-unsafe-mutation): Assigning or deleting a property of a state
    proxy that was not created during the current evaluation of a derived, from inside that evaluation and
    outside `untrack`, MUST throw a runtime error with code `state_unsafe_mutation`. -/
def state_unsafe_mutation_proxy : Req := .of "state.unsafe-mutation.proxy"
    (And.intro @SvelteReactivity.StateExt.unsafe_set
    (And.intro @SvelteReactivity.StateExt.unsafe_delete
    (And.intro @SvelteReactivity.StateExt.unsafe_after
    (And.intro @SvelteReactivity.StateExt.startRun_guarded
    (And.intro @SvelteReactivity.StateExt.react_unsafe_run
    (And.intro @SvelteReactivity.StateExt.derived_unsafe_value
    (And.intro @SvelteReactivity.StateExt.guarded_same
    @SvelteReactivity.StateExt.Rows46.Tracks.same)))))))

/-- **state.unsafe-mutation.template** (sec-state-unsafe-mutation): Assigning state that was not created
    during the evaluation while evaluating a template expression (the condition of an `{#if}` block, or an
    expression tag whose expression calls a function), outside `untrack`, MUST throw a runtime error with code
    ... -/
def state_unsafe_mutation_template : Req := .of "state.unsafe-mutation.template"
    (And.intro @SvelteReactivity.Pkg04State06.template_unsafe
    (And.intro @SvelteReactivity.Pkg04State06.template_reaction_fails
    (And.intro @SvelteReactivity.Pkg04State06.old_source
    (And.intro @SvelteReactivity.Pkg04State06.old_proxy
    @SvelteReactivity.Pkg04State06.checkMutation_flag))))

/-- **state.unsafe-mutation.eager** (sec-state-unsafe-mutation): Writing state that was not created during
    the evaluation while the argument of `$state.eager(...)` is evaluated, or while the callback of
    `$inspect(...).with(fn)` runs (in development mode), MUST throw a runtime error with code
    `state_unsafe_mutation`, also ... -/
def state_unsafe_mutation_eager : Req := .of "state.unsafe-mutation.eager"
    (And.intro @SvelteReactivity.StateExt.startRun_guarded
    (And.intro @SvelteReactivity.StateExt.guarded_same
    (And.intro @SvelteReactivity.StateExt.Rows46.Tracks.same
    (And.intro @SvelteReactivity.StateExt.unsafe_var
    (And.intro @SvelteReactivity.StateExt.unsafe_set
    (And.intro @SvelteReactivity.StateExt.unsafe_delete
    (And.intro @SvelteReactivity.StateExt.unsafe_after
    (And.intro @SvelteReactivity.StateExt.untrack_eager_unsafe
    (And.intro @SvelteReactivity.StateExt.inspect_unsafe
    @SvelteReactivity.StateExt.react_unsafe_run)))))))))

/-- **reactivity.set.unsafe-mutation.derived** (sec-checkmutation): Writing a source while a derived is
    evaluated MUST throw a runtime error with code `state_unsafe_mutation`, unless the source is owned by the
    derived or the write is made inside `untrack`. The error propagates like any exception thrown by the derived
    ... -/
def reactivity_set_unsafe_mutation_derived : Req := .of "reactivity.set.unsafe-mutation.derived"
    (And.intro @SvelteReactivity.StateExt.unsafe_var
    (And.intro @SvelteReactivity.StateExt.unsafe_set
    (And.intro @SvelteReactivity.StateExt.unsafe_after
    (And.intro @SvelteReactivity.StateExt.derived_unsafe_value
    (And.intro @SvelteReactivity.StateExt.untrack_write
    @SvelteReactivity.StateExt.local_var_ok)))))

/-- **reactivity.set.unsafe-mutation.block** (sec-checkmutation): Writing a source while a block effect
    evaluates the expression of a control-flow block or of another construct that a block effect evaluates MUST
    throw a runtime error with code `state_unsafe_mutation`, unless the source is owned by the block effect or
    the ... -/
def reactivity_set_unsafe_mutation_block : Req := .of "reactivity.set.unsafe-mutation.block"
    (And.intro @SvelteReactivity.Pkg07Reactivity09.site_unsafe
    (And.intro @SvelteReactivity.Pkg07Reactivity09.memo_unsafe
    (And.intro @SvelteReactivity.Pkg07Reactivity09.unsafe_run
    (And.intro @SvelteReactivity.Pkg07Reactivity09.unsafe_eval
    (And.intro @SvelteReactivity.Pkg07Reactivity09.conds_next
    (And.intro @SvelteReactivity.Pkg07Reactivity09.conds_head
    (And.intro @SvelteReactivity.Pkg07Reactivity09.trav_throws
    @SvelteReactivity.Pkg07Reactivity09.flush_throws)))))))

/-- **reactivity.set.unsafe-mutation.eager** (sec-checkmutation): A write made while an eager effect runs
    (for example in the callback of `$inspect(...).with`, which runs untracked) to a source that is not an owned
    source of the eager effect MUST throw a runtime error with code `state_unsafe_mutation`, even inside ... -/
def reactivity_set_unsafe_mutation_eager : Req := .of "reactivity.set.unsafe-mutation.eager"
    (And.intro @SvelteReactivity.Pkg07Reactivity09.unsafe_run
    (And.intro @SvelteReactivity.Pkg07Reactivity09.eager_unsafe
    (And.intro @SvelteReactivity.Pkg07Reactivity09.eager_throws
    (And.intro @SvelteReactivity.Pkg07Reactivity09.visit_dirty
    (And.intro @SvelteReactivity.Pkg07Reactivity09.visit_maybe
    (And.intro @SvelteReactivity.Pkg07Reactivity09.next_unsafe
    (And.intro @SvelteReactivity.Pkg07Reactivity09.owned_passes
    @SvelteReactivity.Pkg07Reactivity09.check_iff)))))))

/-- **effect.tracking** (sec-effect-tracking-runtime-client): `$effect.tracking()` MUST return `true` during
    the synchronous execution of the function of an `$effect` or `$effect.pre`, of a template expression, and of
    a derived (whatever reads it), and `false` at the top level of a component's instance script, in event ...
    -/
def effect_tracking : Req := .of "effect.tracking"
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.tracking_position
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.tracking_somewhere
    (And.intro @SvelteReactivity.Pkg05DerivedEffects07.await_later
    @SvelteReactivity.Pkg05DerivedEffects07.later_callback)))

/-- **reactivity.inv.no-spurious-reruns** (sec-reactivity-invariant-reruns): An effect MUST re-run only if,
    since its last run started, a signal that the run read outside `untrack` changed. The rule is about
    versions, not values: a source written and written back before the flush (`count++; count--`) still re-runs
    the effects that ... -/
def reactivity_inv_no_spurious_reruns : Req := .of "reactivity.inv.no-spurious-reruns"
    (And.intro @SvelteReactivity.Pkg07Reactivity06.no_spurious_reruns
    (And.intro @SvelteReactivity.Pkg07Reactivity06.teardown_writes
    (And.intro @SvelteReactivity.Pkg07Reactivity06.reachable_good
    (And.intro @SvelteReactivity.Pkg07Reactivity06.get_dynamic
    (And.intro @SvelteReactivity.Pkg07Reactivity06.rerun_needs_change
    (And.intro @SvelteReactivity.Pkg07Reactivity06.flush_no_spurious
    (And.intro @SvelteReactivity.Pkg07Reactivity06.path_creates
    @SvelteReactivity.Pkg07Reactivity06.path_resumed)))))))

/-- **if.test-reevaluation** (sec-createifblock): When the block runs, a test that is reached (in the sense
    of if.test-order) MUST be evaluated if it has not been evaluated by an earlier run of the block, or if a
    signal that its most recent evaluation read outside `untrack` has changed since. Otherwise, ... -/
def if_test_reevaluation : Req := .of "if.test-reevaluation"
    (And.intro @SvelteRender.Pkg09ControlFlow07.if_test_reevaluation
    (And.intro @SvelteRender.Pkg09ControlFlow07.if_test_evaluated_iff
    @SvelteRender.Pkg09ControlFlow07.chain_must))

/-- **ce.lifecycle.no-context** (sec-host-connected): The instance MUST be created without a parent
    component context: `getContext` in the hosted component does not see the contexts of a component whose
    template contains the element (sec-getcontext). -/
def ce_lifecycle_no_context : Req := .of "ce.lifecycle.no-context"
    (And.intro @SvelteElements.Pkg19CustomElements06.reads_from_empty
    (And.intro @SvelteElements.Pkg19CustomElements06.outer_invisible
    @SvelteElements.Pkg19CustomElements06.events_from))

/-- **ce.lifecycle.no-flush** (sec-host-connected): Creating the instance MUST NOT flush: the instance
    script and the template are evaluated when the instance is created, but the effects of the instance
    (including `$effect` and `onMount` callbacks) run at the next flush (a later microtask, or an explicit ...
    -/
def ce_lifecycle_no_flush : Req := .of "ce.lifecycle.no-flush"
    (And.intro @SvelteElements.Pkg19CustomElements06.create_no_flush
    (And.intro @SvelteElements.Pkg19CustomElements06.runs_need_flush
    (And.intro @SvelteElements.Pkg19CustomElements06.first_flush
    @SvelteElements.Pkg19CustomElements06.flush_ops)))

/-- **ce.lifecycle.destroy** (sec-host-disconnected): When an element with an instance is disconnected and
    is still disconnected one microtask later, the instance MUST be destroyed: its teardown functions and
    `onDestroy` callbacks run and the nodes it rendered are removed from the target. -/
def ce_lifecycle_destroy : Req := .of "ce.lifecycle.destroy"
    (And.intro @SvelteElements.Pkg19CustomElements06.destroy_removes
    (And.intro @SvelteElements.Pkg19CustomElements06.destroy_after_flush
    @SvelteElements.Pkg19CustomElements06.disconnect_destroys))

/-- **ce.compile.css-before-effects** (sec-custom-element-styles): The style sheet MUST be added when the
    first effects of the instance run (AppendStyles, sec-css-output-injected-client), before the `$effect` and
    `onMount` callbacks of the instance first run: those callbacks find the `style` element in the root node
    (for ... -/
def ce_compile_css_before_effects : Req := .of "ce.compile.css-before-effects"
    (And.intro @SvelteElements.CE.CEInt.doc_style_before
    (And.intro @SvelteElements.CE.Ext.x_style
    @SvelteElements.CE.Ext.x_style_flush))

/-- **event.delegate.late-registration** (sec-event-delegation-requirements): A delegated event type that is
    first registered with SetDelegatedHandler after a delegation root was created (for example by a component
    whose module is evaluated after `mount`, through a dynamic `import()`, or by a spread event handler whose
    key first ... -/
def event_delegate_late_registration : Req := .of "event.delegate.late-registration"
    (And.intro @SvelteRender.Pkg12Events01.late_listens
    (And.intro @SvelteRender.Pkg12Events01.late_registration_any
    (And.intro @SvelteRender.Pkg12Events01.once_or_stopped
    @SvelteRender.Pkg12Events01.once_in_document)))

/-- **reactivity.effect.teardown-previous-values** (sec-teardownvalue): A teardown that runs during a flush
    (because its effect re-runs or is destroyed by the flush) MUST see, when it reads sources and deriveds, the
    values they had before the writes of the batch being flushed, except for sources written by teardowns ... -/
def reactivity_effect_teardown_previous_values : Req := .of "reactivity.effect.teardown-previous-values"
    (And.intro @SvelteReactivity.Pkg07Reactivity11.teardown_previous_values
    (And.intro @SvelteReactivity.Pkg07Reactivity11.nested_first
    (And.intro @SvelteReactivity.Pkg07Reactivity11.teardown_view_inv
    (And.intro @SvelteReactivity.Pkg07Reactivity11.program_teardown_view
    (And.intro @SvelteReactivity.Pkg07Reactivity02.teardown_previous_values
    (And.intro @SvelteReactivity.Pkg07Reactivity11.write_after_nested
    (And.intro @SvelteReactivity.Pkg07Reactivity07.commit_view
    @SvelteReactivity.Pkg07Reactivity07.early_spec)))))))

/-- **reactivity.effect.teardown-own-writes** (sec-teardownvalue): Writes made by a teardown MUST be visible
    to it and to the teardowns that run after it in the batch, including a write of a value equal to the
    source's current value (after which the teardown sees the current value instead of the value from before the
    batch); ... -/
def reactivity_effect_teardown_own_writes : Req := .of "reactivity.effect.teardown-own-writes"
    (And.intro @SvelteReactivity.Pkg07Reactivity11.teardown_own_writes
    (And.intro @SvelteReactivity.Pkg07Reactivity11.teardown_write_now
    (And.intro @SvelteReactivity.Pkg07Reactivity11.effect_write
    (And.intro @SvelteReactivity.Pkg07Reactivity11.nested_first
    (And.intro @SvelteReactivity.Pkg07Reactivity11.program_teardown_view
    (And.intro @SvelteReactivity.Pkg07Reactivity02.teardown_own_writes
    @SvelteReactivity.Pkg07Reactivity02.teardown_write_now))))))

/-- **reactivity.inv.teardown-view** (sec-reactivity-invariant-teardowns): A teardown run by a flush,
    because its effect re-runs or is destroyed by that flush, MUST see the values that its batch's writes
    replaced, its own writes and those of the teardowns that ran before it in the batch, and the writes of
    earlier batches of the same ... -/
def reactivity_inv_teardown_view : Req := .of "reactivity.inv.teardown-view"
    (And.intro @SvelteReactivity.Pkg07Reactivity11.teardown_view_inv
    (And.intro @SvelteReactivity.Pkg07Reactivity11.program_teardown_view
    (And.intro @SvelteReactivity.Pkg07Reactivity11.Undone.sound
    (And.intro @SvelteReactivity.Pkg07Reactivity11.Undone.total
    (And.intro @SvelteReactivity.Pkg07Reactivity11.Undone.unique
    (And.intro @SvelteReactivity.Pkg07Reactivity11.Sees.unique
    (And.intro @SvelteReactivity.Pkg07Reactivity11.nested_first
    (And.intro @SvelteReactivity.Pkg07Reactivity11.effect_write
    (And.intro @SvelteReactivity.Pkg07Reactivity11.user_effect_write
    (And.intro @SvelteReactivity.Pkg07Reactivity11.user_effects_start
    (And.intro @SvelteReactivity.Pkg07Reactivity11.write_after_nested
    (And.intro @SvelteReactivity.Pkg07Reactivity11.nested_after
    (And.intro @SvelteReactivity.Pkg07Reactivity11.teardown_outside
    (And.intro @SvelteReactivity.Pkg07Reactivity11.teardown_records_nothing
    (And.intro @SvelteReactivity.Pkg07Reactivity02.teardown_view_inv
    (And.intro @SvelteReactivity.Pkg07Reactivity07.commit_view
    @SvelteReactivity.Pkg07Reactivity07.early_spec))))))))))))))))

end SvelteElements.Pkg00Front18.Reqs
