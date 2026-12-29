/-
  Annex D.10 (SvelteStdlib), work package 00-front-10: conformance.runtime.exports, the exports with
  the behavior specified for them (sec-conformance-runtime-exports).

  For each export below, on each side, a structure has one field for each requirement of the clauses
  that specify it. The type of the field is the statement of the theorems that prove the requirement
  on the model of the function, in the library that has the model, so a value of the structure is a
  proof that the model satisfies the whole clause. `Behaves` maps an export to its structure, and
  is false for an export without one; `exports_behave` joins it with the linking of
  SvelteStdlib/Pkg00Front10.lean. The exports whose clauses have a requirement without a theorem
  are in `pending` (conformance.runtime.exports is proved for all exports in Pkg00Front18.lean); `accounted` proves that
  the two lists together are the table.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-runtime-exports).
-/
import SvelteStdlib.Pkg00Front10
import SvelteAsync.Fork
import SvelteAsync.FullTheorems
import SvelteAsync.IntSettled
import SvelteAsync.Invariants
import SvelteAsync.Lemmas
import SvelteAsync.Pkg08Async05Main
import SvelteAsync.Pkg08Async05Signals
import SvelteAsync.Pkg08Async06Cause
import SvelteAsync.Pkg08Async06Effects
import SvelteAsync.Pkg08Async06Fork
import SvelteAsync.Theorems
import SvelteElements.Pkg22CustomRenderers01ClientProofs
import SvelteElements.R1920BOptsAction
import SvelteElements.R1920BOptsActionLive
import SvelteLegacy.ELIntServer
import SvelteLegacy.LegacyFullApi
import SvelteReactivity.MachineDerivedProofs
import SvelteReactivity.MachineEffectProofs
import SvelteReactivity.Pkg05DerivedEffects07Rerun
import SvelteReactivity.Pkg07Reactivity01Batch
import SvelteReactivity.Pkg07Reactivity01Nested
import SvelteReactivity.Pkg07Reactivity01Reqs
import SvelteReactivity.Pkg07Reactivity01Returns
import SvelteReactivity.Pkg07Reactivity01Values
import SvelteReactivity.Pkg07Reactivity08Reqs
import SvelteReactivity.RunProofs
import SvelteReactivity.StateIntEager
import SvelteReactivity.Theorems
import SvelteRender.ComponentsApi
import SvelteRender.ComponentsLaws
import SvelteRender.ComponentsMaps
import SvelteRender.ComponentsScript
import SvelteRender.IntegLife
import SvelteRender.IntegTree
import SvelteRender.LinkMachineMain
import SvelteRender.Pkg15Components06Context
import SvelteRender.Pkg15Components06Create
import SvelteRender.Pkg15Components06Laws
import SvelteRender.Pkg15Components07Later
import SvelteRender.Pkg15Components07Places
import SvelteRender.Pkg15Components07Reqs
import SvelteRender.Pkg15Components08Reqs
import SvelteRender.Reactive
import SvelteRender.Rows1016Context
import SvelteRender.Rows1016Main
import SvelteRender.Rows1016Step
import SvelteSSR.FullApi
import SvelteSSR.FullHydratable
import SvelteSSR.HydSer
import SvelteSSR.HydSerProps
import SvelteSSR.HydTable
import SvelteSSR.HydTableSer
import SvelteSSR.Pkg08Async09Calls
import SvelteSSR.Pkg18SsrHydration01Digest
import SvelteSSR.Pkg18SsrHydration01Perform
import SvelteSSR.Pkg18SsrHydration01Prefix
import SvelteSSR.Pkg18SsrHydration01Proofs
import SvelteSSR.Pkg18SsrHydration01Result
import SvelteSSR.Pkg18SsrHydration02Fresh
import SvelteSSR.Pkg18SsrHydration02Results
import SvelteSSR.Pkg18SsrHydration03Client
import SvelteSSR.Pkg18SsrHydration03Moments
import SvelteSSR.Pkg18SsrHydration03Proofs
import SvelteSSR.Pkg18SsrHydration03Values
import SvelteSSR.Pkg18SsrHydration04Hydrate
import SvelteSSR.Pkg18SsrHydration04Server
import SvelteSSR.Pkg18SsrHydration04Tear
import SvelteSSR.Pkg00Front31Run
import SvelteSSR.Pkg18SsrHydration06Audit
import SvelteSSR.Pkg18SsrHydration06Proofs
import SvelteSSR.Rows1822HydRun
import SvelteSSR.Rows1822SpecInt
import SvelteSSR.Rows1822Store
import SvelteSSR.SsrExtMarkers
import SvelteSSR.SsrExtMarkersAll
import SvelteSSR.SsrExtUpdateRun
import SvelteSSR.SsrIntRoot
import SvelteSSR.Theorems

namespace SvelteElements.Pkg00Front10

open SvelteStdlib.Pkg00Front10

/-- The runtime used with client code or with server code (sec-conformance-runtime-exports). -/
inductive Side where
  | client
  | server
deriving DecidableEq, Repr

/-- The lists of conditions that select a side. -/
def Side.Conditions : Side → List String → Prop
  | .client => ClientConditions
  | .server => ServerConditions

/-- `flushSync` in the client runtime (sec-flush). -/
structure ClientFlushSync : Prop where
  /-- batch.flushsync.applies -/
  batchFlushsyncApplies :
    type_of% @SvelteReactivity.flush_consistent ∧
    type_of% @SvelteReactivity.no_lost_updates ∧
    type_of% @SvelteReactivity.XM.flush_returns_clean ∧
    type_of% @SvelteRender.dom_after_flush
  /-- batch.flushsync.idle -/
  batchFlushsyncIdle :
    type_of% @SvelteReactivity.Pkg07Reactivity01.flushSync_idle ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.flushSync_nothing_scheduled ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.flushNow_returns
  /-- batch.flushsync.callback -/
  batchFlushsyncCallback :
    type_of% @SvelteReactivity.Pkg07Reactivity01.flushSync_callback ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.flushSync_returns ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.flushNow_returns ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.flushSync_first_throws
  /-- batch.flushsync.falsy-callback -/
  batchFlushsyncFalsyCallback :
    type_of% @SvelteReactivity.Pkg07Reactivity01.flushSync_falsy
  /-- batch.flushsync.callback-throws -/
  batchFlushsyncCallbackThrows :
    type_of% @SvelteReactivity.Pkg07Reactivity01.flushSync_callback_throws ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.batch_flushed
  /-- batch.flushsync.nested -/
  batchFlushsyncNested :
    type_of% @SvelteReactivity.Pkg07Reactivity01.nested_flush ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.nested_flush_applies ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.nested_flush_left ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.calls_inv

/-- The model of `flushSync` satisfies these requirements. -/
theorem ClientFlushSync.holds : ClientFlushSync where
  batchFlushsyncApplies :=
    ⟨@SvelteReactivity.flush_consistent,
     @SvelteReactivity.no_lost_updates,
     @SvelteReactivity.XM.flush_returns_clean,
     @SvelteRender.dom_after_flush⟩
  batchFlushsyncIdle :=
    ⟨@SvelteReactivity.Pkg07Reactivity01.flushSync_idle,
     @SvelteReactivity.Pkg07Reactivity01.flushSync_nothing_scheduled,
     @SvelteReactivity.Pkg07Reactivity01.flushNow_returns⟩
  batchFlushsyncCallback :=
    ⟨@SvelteReactivity.Pkg07Reactivity01.flushSync_callback,
     @SvelteReactivity.Pkg07Reactivity01.flushSync_returns,
     @SvelteReactivity.Pkg07Reactivity01.flushNow_returns,
     @SvelteReactivity.Pkg07Reactivity01.flushSync_first_throws⟩
  batchFlushsyncFalsyCallback := @SvelteReactivity.Pkg07Reactivity01.flushSync_falsy
  batchFlushsyncCallbackThrows :=
    ⟨@SvelteReactivity.Pkg07Reactivity01.flushSync_callback_throws,
     @SvelteReactivity.Pkg07Reactivity01.batch_flushed⟩
  batchFlushsyncNested :=
    ⟨@SvelteReactivity.Pkg07Reactivity01.nested_flush,
     @SvelteReactivity.Pkg07Reactivity01.nested_flush_applies,
     @SvelteReactivity.Pkg07Reactivity01.nested_flush_left,
     @SvelteReactivity.Pkg07Reactivity01.calls_inv⟩

/-- `tick` in the client runtime (sec-tick). -/
structure ClientTick : Prop where
  /-- tick.applies-pending -/
  tickAppliesPending :
    type_of% @SvelteReactivity.Pkg07Reactivity01.tick_after_flush ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.tick_settles ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.tick_idle_async ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.tick_resolves ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.clean_values
  /-- tick.idle -/
  tickIdle :
    type_of% @SvelteReactivity.Pkg07Reactivity01.tick_idle ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.tick_idle_async ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.tick_after_flush ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.tick_resolves

/-- The model of `tick` satisfies these requirements. -/
theorem ClientTick.holds : ClientTick where
  tickAppliesPending :=
    ⟨@SvelteReactivity.Pkg07Reactivity01.tick_after_flush,
     @SvelteReactivity.Pkg07Reactivity01.tick_settles,
     @SvelteReactivity.Pkg07Reactivity01.tick_idle_async,
     @SvelteReactivity.Pkg07Reactivity01.tick_resolves,
     @SvelteReactivity.Pkg07Reactivity01.clean_values⟩
  tickIdle :=
    ⟨@SvelteReactivity.Pkg07Reactivity01.tick_idle,
     @SvelteReactivity.Pkg07Reactivity01.tick_idle_async,
     @SvelteReactivity.Pkg07Reactivity01.tick_after_flush,
     @SvelteReactivity.Pkg07Reactivity01.tick_resolves⟩

/-- `settled` in the client runtime (sec-settled, sec-async-settled). -/
structure ClientSettled : Prop where
  /-- batch.settled -/
  batchSettled :
    type_of% @SvelteReactivity.Pkg07Reactivity01.settled_after_flush ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.settled_resolves ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.settled_by_microtask ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.round_visits ∧
    type_of% @SvelteAsync.Full.Conn.int_settled_resolves ∧
    type_of% @SvelteAsync.Full.Conn.int_settled_waits ∧
    type_of% @SvelteReactivity.Pkg07Reactivity01.settled_resolves_undefined
  /-- batch.settled-idle -/
  batchSettledIdle :
    type_of% @SvelteAsync.Full.Conn.int_settled_idle
  /-- async.settled.resolves -/
  asyncSettledResolves :
    type_of% @SvelteAsync.Full.Conn.int_settled_resolves ∧
    type_of% @SvelteAsync.Full.Conn.int_settled_waits ∧
    type_of% @SvelteAsync.Full.full_effect_pending_zero
  /-- async.settled.merged -/
  asyncSettledMerged :
    type_of% @SvelteAsync.Full.Conn.int_settled_merged ∧
    type_of% @SvelteAsync.Full.Conn.int_settled_waits
  /-- async.settled.idle -/
  asyncSettledIdle :
    type_of% @SvelteAsync.Full.Conn.int_settled_idle

/-- The model of `settled` satisfies these requirements. -/
theorem ClientSettled.holds : ClientSettled where
  batchSettled :=
    ⟨@SvelteReactivity.Pkg07Reactivity01.settled_after_flush,
     @SvelteReactivity.Pkg07Reactivity01.settled_resolves,
     @SvelteReactivity.Pkg07Reactivity01.settled_by_microtask,
     @SvelteReactivity.Pkg07Reactivity01.round_visits,
     @SvelteAsync.Full.Conn.int_settled_resolves,
     @SvelteAsync.Full.Conn.int_settled_waits,
     @SvelteReactivity.Pkg07Reactivity01.settled_resolves_undefined⟩
  batchSettledIdle := @SvelteAsync.Full.Conn.int_settled_idle
  asyncSettledResolves :=
    ⟨@SvelteAsync.Full.Conn.int_settled_resolves,
     @SvelteAsync.Full.Conn.int_settled_waits,
     @SvelteAsync.Full.full_effect_pending_zero⟩
  asyncSettledMerged :=
    ⟨@SvelteAsync.Full.Conn.int_settled_merged,
     @SvelteAsync.Full.Conn.int_settled_waits⟩
  asyncSettledIdle := @SvelteAsync.Full.Conn.int_settled_idle

/-- `untrack` in the client runtime (sec-untrack, sec-reactivity-invariant-batching). -/
structure ClientUntrack : Prop where
  /-- untrack.reads -/
  untrackReads :
    type_of% @SvelteReactivity.Pkg07Reactivity08.no_reaction ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.dependency_origin ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.untracked_records_nothing ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.untracked_places ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.untracked_derived ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.evaluation_deps
  /-- untrack.returns -/
  untrackReturns :
    type_of% @SvelteReactivity.Pkg07Reactivity08.untrack_once ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.untrack_result ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.stateExt_untrack
  /-- untrack.nested -/
  untrackNested :
    type_of% @SvelteReactivity.Pkg07Reactivity08.nested_inner ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.nested_log ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.untrack_restores ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.stateExt_nested
  /-- untrack.throws -/
  untrackThrows :
    type_of% @SvelteReactivity.Pkg07Reactivity08.untrack_once ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.untrack_result ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.untrack_restores ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.stateExt_untrack ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.stateExt_nested
  /-- untrack.inv.untracked -/
  untrackInvUntracked :
    type_of% @SvelteReactivity.Pkg07Reactivity08.dependency_origin ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.no_reaction ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.untracked_inv ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.untracked_inv_derived ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.write_reaches_iff ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.callback_no_rerun ∧
    type_of% @SvelteReactivity.Pkg07Reactivity08.untracked_derived ∧
    type_of% @SvelteReactivity.Pkg05DerivedEffects07.fresh_not_run ∧
    type_of% @SvelteReactivity.Pkg05DerivedEffects07.not_dependency ∧
    type_of% @SvelteReactivity.getU_ok ∧
    type_of% @SvelteReactivity.XM.consistency

/-- The model of `untrack` satisfies these requirements. -/
theorem ClientUntrack.holds : ClientUntrack where
  untrackReads :=
    ⟨@SvelteReactivity.Pkg07Reactivity08.no_reaction,
     @SvelteReactivity.Pkg07Reactivity08.dependency_origin,
     @SvelteReactivity.Pkg07Reactivity08.untracked_records_nothing,
     @SvelteReactivity.Pkg07Reactivity08.untracked_places,
     @SvelteReactivity.Pkg07Reactivity08.untracked_derived,
     @SvelteReactivity.Pkg07Reactivity08.evaluation_deps⟩
  untrackReturns :=
    ⟨@SvelteReactivity.Pkg07Reactivity08.untrack_once,
     @SvelteReactivity.Pkg07Reactivity08.untrack_result,
     @SvelteReactivity.Pkg07Reactivity08.stateExt_untrack⟩
  untrackNested :=
    ⟨@SvelteReactivity.Pkg07Reactivity08.nested_inner,
     @SvelteReactivity.Pkg07Reactivity08.nested_log,
     @SvelteReactivity.Pkg07Reactivity08.untrack_restores,
     @SvelteReactivity.Pkg07Reactivity08.stateExt_nested⟩
  untrackThrows :=
    ⟨@SvelteReactivity.Pkg07Reactivity08.untrack_once,
     @SvelteReactivity.Pkg07Reactivity08.untrack_result,
     @SvelteReactivity.Pkg07Reactivity08.untrack_restores,
     @SvelteReactivity.Pkg07Reactivity08.stateExt_untrack,
     @SvelteReactivity.Pkg07Reactivity08.stateExt_nested⟩
  untrackInvUntracked :=
    ⟨@SvelteReactivity.Pkg07Reactivity08.dependency_origin,
     @SvelteReactivity.Pkg07Reactivity08.no_reaction,
     @SvelteReactivity.Pkg07Reactivity08.untracked_inv,
     @SvelteReactivity.Pkg07Reactivity08.untracked_inv_derived,
     @SvelteReactivity.Pkg07Reactivity08.write_reaches_iff,
     @SvelteReactivity.Pkg07Reactivity08.callback_no_rerun,
     @SvelteReactivity.Pkg07Reactivity08.untracked_derived,
     @SvelteReactivity.Pkg05DerivedEffects07.fresh_not_run,
     @SvelteReactivity.Pkg05DerivedEffects07.not_dependency,
     @SvelteReactivity.getU_ok,
     @SvelteReactivity.XM.consistency⟩

/-- `onMount` in the client runtime (sec-lifecycle-requirements). -/
structure ClientOnMount : Prop where
  /-- lifecycle.onmount.timing -/
  lifecycleOnmountTiming :
    type_of% @SvelteRender.Pkg15Components08.onMount_runs ∧
    type_of% @SvelteRender.Pkg15Components08.callback_in_document ∧
    type_of% @SvelteRender.Pkg15Components08.only_flush_runs ∧
    type_of% @SvelteRender.Pkg15Components08.mount_defers ∧
    type_of% @SvelteRender.Pkg15Components08.nodes_together
  /-- lifecycle.onmount.order -/
  lifecycleOnmountOrder :
    type_of% @SvelteRender.Comp.mount_runs_order ∧
    type_of% @SvelteRender.Link.machine_mount_order ∧
    type_of% @SvelteRender.Upd.machine_flush_order
  /-- lifecycle.onmount.effect -/
  lifecycleOnmountEffect :
    type_of% @SvelteRender.Comp.mount_runs_order ∧
    type_of% @SvelteRender.Upd.machine_flush_order
  /-- lifecycle.onmount.untracked -/
  lifecycleOnmountUntracked :
    type_of% @SvelteRender.Pkg15Components08.onMount_once ∧
    type_of% @SvelteRender.Pkg15Components08.onMount_stays ∧
    type_of% @SvelteRender.Pkg15Components08.never_called ∧
    type_of% @SvelteRender.Pkg15Components08.destroyed_before_flush ∧
    type_of% @SvelteRender.Pkg15Components08.not_run_not_cleaned
  /-- lifecycle.onmount.cleanup -/
  lifecycleOnmountCleanup :
    type_of% @SvelteRender.Pkg15Components08.onMount_cleanup ∧
    type_of% @SvelteRender.Pkg15Components08.cleans_eq
  /-- lifecycle.during-init -/
  lifecycleDuringInit :
    type_of% @SvelteRender.Pkg15Components07.during_init ∧
    type_of% @SvelteRender.Pkg15Components07.call_act ∧
    type_of% @SvelteRender.Pkg15Components07.hook_runs ∧
    type_of% @SvelteRender.Pkg15Components07.teardown_registered ∧
    type_of% @SvelteRender.Pkg15Components07.destroyed_with ∧
    type_of% @SvelteRender.Pkg15Components07.tears_run ∧
    type_of% @SvelteRender.Pkg15Components07.during_init_anywhere ∧
    type_of% @SvelteRender.Pkg15Components07.hook_in_reaction
  /-- lifecycle.outside -/
  lifecycleOutside :
    type_of% @SvelteRender.Pkg15Components07.lifecycle_outside ∧
    type_of% @SvelteRender.Pkg15Components07.handler_act ∧
    type_of% @SvelteRender.Pkg15Components07.call_act ∧
    type_of% @SvelteRender.Pkg15Components07.lifecycle_inside ∧
    type_of% @SvelteRender.Pkg15Components07.current

/-- The model of `onMount` satisfies these requirements. -/
theorem ClientOnMount.holds : ClientOnMount where
  lifecycleOnmountTiming :=
    ⟨@SvelteRender.Pkg15Components08.onMount_runs,
     @SvelteRender.Pkg15Components08.callback_in_document,
     @SvelteRender.Pkg15Components08.only_flush_runs,
     @SvelteRender.Pkg15Components08.mount_defers,
     @SvelteRender.Pkg15Components08.nodes_together⟩
  lifecycleOnmountOrder :=
    ⟨@SvelteRender.Comp.mount_runs_order,
     @SvelteRender.Link.machine_mount_order,
     @SvelteRender.Upd.machine_flush_order⟩
  lifecycleOnmountEffect :=
    ⟨@SvelteRender.Comp.mount_runs_order,
     @SvelteRender.Upd.machine_flush_order⟩
  lifecycleOnmountUntracked :=
    ⟨@SvelteRender.Pkg15Components08.onMount_once,
     @SvelteRender.Pkg15Components08.onMount_stays,
     @SvelteRender.Pkg15Components08.never_called,
     @SvelteRender.Pkg15Components08.destroyed_before_flush,
     @SvelteRender.Pkg15Components08.not_run_not_cleaned⟩
  lifecycleOnmountCleanup :=
    ⟨@SvelteRender.Pkg15Components08.onMount_cleanup,
     @SvelteRender.Pkg15Components08.cleans_eq⟩
  lifecycleDuringInit :=
    ⟨@SvelteRender.Pkg15Components07.during_init,
     @SvelteRender.Pkg15Components07.call_act,
     @SvelteRender.Pkg15Components07.hook_runs,
     @SvelteRender.Pkg15Components07.teardown_registered,
     @SvelteRender.Pkg15Components07.destroyed_with,
     @SvelteRender.Pkg15Components07.tears_run,
     @SvelteRender.Pkg15Components07.during_init_anywhere,
     @SvelteRender.Pkg15Components07.hook_in_reaction⟩
  lifecycleOutside :=
    ⟨@SvelteRender.Pkg15Components07.lifecycle_outside,
     @SvelteRender.Pkg15Components07.handler_act,
     @SvelteRender.Pkg15Components07.call_act,
     @SvelteRender.Pkg15Components07.lifecycle_inside,
     @SvelteRender.Pkg15Components07.current⟩

/-- `onDestroy` in the client runtime (sec-lifecycle-requirements). -/
structure ClientOnDestroy : Prop where
  /-- lifecycle.ondestroy -/
  lifecycleOndestroy :
    type_of% @SvelteRender.Pkg15Components08.onDestroy_once ∧
    type_of% @SvelteRender.Pkg15Components08.never_called ∧
    type_of% @SvelteRender.Pkg15Components08.destroyed_before_flush ∧
    type_of% @SvelteRender.Pkg15Components08.cleans_eq ∧
    type_of% @SvelteRender.Pkg15Components08.not_run_not_cleaned
  /-- lifecycle.ondestroy.order -/
  lifecycleOndestroyOrder :
    type_of% @SvelteRender.Comp.unmount_order ∧
    type_of% @SvelteRender.Comp.slot_switch ∧
    type_of% @SvelteRender.Upd.machine_unmount_spec ∧
    type_of% @SvelteRender.Upd.machine_flush_teardowns_d1
  /-- lifecycle.ondestroy.after-removal -/
  lifecycleOndestroyAfterRemoval :
    type_of% @SvelteRender.Pkg15Components08.called_after_removal ∧
    type_of% @SvelteRender.Pkg15Components08.destroy_order ∧
    type_of% @SvelteRender.Pkg15Components08.cleans_eq

/-- The model of `onDestroy` satisfies these requirements. -/
theorem ClientOnDestroy.holds : ClientOnDestroy where
  lifecycleOndestroy :=
    ⟨@SvelteRender.Pkg15Components08.onDestroy_once,
     @SvelteRender.Pkg15Components08.never_called,
     @SvelteRender.Pkg15Components08.destroyed_before_flush,
     @SvelteRender.Pkg15Components08.cleans_eq,
     @SvelteRender.Pkg15Components08.not_run_not_cleaned⟩
  lifecycleOndestroyOrder :=
    ⟨@SvelteRender.Comp.unmount_order,
     @SvelteRender.Comp.slot_switch,
     @SvelteRender.Upd.machine_unmount_spec,
     @SvelteRender.Upd.machine_flush_teardowns_d1⟩
  lifecycleOndestroyAfterRemoval :=
    ⟨@SvelteRender.Pkg15Components08.called_after_removal,
     @SvelteRender.Pkg15Components08.destroy_order,
     @SvelteRender.Pkg15Components08.cleans_eq⟩

/-- `getContext` in the client runtime (sec-context-requirements). -/
structure ClientGetContext : Prop where
  /-- context.get -/
  contextGet :
    type_of% @SvelteRender.Comp.mount_read ∧
    type_of% @SvelteRender.Comp.cget_applySets ∧
    type_of% @SvelteRender.Comp.inst_read ∧
    type_of% @SvelteRender.Integ.xmount_read ∧
    type_of% @SvelteRender.Upd.machine_flush_reads ∧
    type_of% @SvelteRender.Integ.mount_flush_log
  /-- context.get.missing -/
  contextGetMissing :
    type_of% @SvelteRender.Comp.mount_read ∧
    type_of% @SvelteRender.Comp.cget_applySets_unset ∧
    type_of% @SvelteRender.Upd.machine_flush_reads ∧
    type_of% @SvelteRender.Integ.mount_flush_log
  /-- context.get.nearest -/
  contextGetNearest :
    type_of% @SvelteRender.Comp.mount_read ∧
    type_of% @SvelteRender.Comp.cget_nearest ∧
    type_of% @SvelteRender.Upd.machine_flush_reads
  /-- context.key -/
  contextKey :
    type_of% @SvelteRender.Pkg15Components06.svz_iff ∧
    type_of% @SvelteRender.Pkg15Components06.svz_num ∧
    type_of% @SvelteRender.Pkg15Components06.svz_types ∧
    type_of% @SvelteRender.Pkg15Components06.read_after_set ∧
    type_of% @SvelteRender.Pkg15Components06.same_key ∧
    type_of% @SvelteRender.Pkg15Components06.read_nearest ∧
    type_of% @SvelteRender.Pkg15Components06.all_entries
  /-- context.parent.render-tree -/
  contextParentRenderTree :
    type_of% @SvelteRender.Integ.xev_expand ∧
    type_of% @SvelteRender.Integ.xmount_read ∧
    type_of% @SvelteRender.Upd.machine_flush_reads
  /-- context.in-reaction -/
  contextInReaction :
    type_of% @SvelteRender.Pkg15Components07.reaction_context ∧
    type_of% @SvelteRender.Pkg15Components07.in_reaction ∧
    type_of% @SvelteRender.Pkg15Components07.in_reaction_map ∧
    type_of% @SvelteRender.Pkg15Components07.current ∧
    type_of% @SvelteRender.Pkg15Components07.grow_later ∧
    type_of% @SvelteRender.Pkg15Components07.effect_context ∧
    type_of% @SvelteRender.Pkg15Components07.derived_context ∧
    type_of% @SvelteRender.Pkg15Components07.reaction_reads ∧
    type_of% @SvelteRender.Pkg15Components07.during_init_anywhere
  /-- context.outside -/
  contextOutside :
    type_of% @SvelteRender.Integ.handlers_throw ∧
    type_of% @SvelteRender.Integ.mountW_cur

/-- The model of `getContext` satisfies these requirements. -/
theorem ClientGetContext.holds : ClientGetContext where
  contextGet :=
    ⟨@SvelteRender.Comp.mount_read,
     @SvelteRender.Comp.cget_applySets,
     @SvelteRender.Comp.inst_read,
     @SvelteRender.Integ.xmount_read,
     @SvelteRender.Upd.machine_flush_reads,
     @SvelteRender.Integ.mount_flush_log⟩
  contextGetMissing :=
    ⟨@SvelteRender.Comp.mount_read,
     @SvelteRender.Comp.cget_applySets_unset,
     @SvelteRender.Upd.machine_flush_reads,
     @SvelteRender.Integ.mount_flush_log⟩
  contextGetNearest :=
    ⟨@SvelteRender.Comp.mount_read,
     @SvelteRender.Comp.cget_nearest,
     @SvelteRender.Upd.machine_flush_reads⟩
  contextKey :=
    ⟨@SvelteRender.Pkg15Components06.svz_iff,
     @SvelteRender.Pkg15Components06.svz_num,
     @SvelteRender.Pkg15Components06.svz_types,
     @SvelteRender.Pkg15Components06.read_after_set,
     @SvelteRender.Pkg15Components06.same_key,
     @SvelteRender.Pkg15Components06.read_nearest,
     @SvelteRender.Pkg15Components06.all_entries⟩
  contextParentRenderTree :=
    ⟨@SvelteRender.Integ.xev_expand,
     @SvelteRender.Integ.xmount_read,
     @SvelteRender.Upd.machine_flush_reads⟩
  contextInReaction :=
    ⟨@SvelteRender.Pkg15Components07.reaction_context,
     @SvelteRender.Pkg15Components07.in_reaction,
     @SvelteRender.Pkg15Components07.in_reaction_map,
     @SvelteRender.Pkg15Components07.current,
     @SvelteRender.Pkg15Components07.grow_later,
     @SvelteRender.Pkg15Components07.effect_context,
     @SvelteRender.Pkg15Components07.derived_context,
     @SvelteRender.Pkg15Components07.reaction_reads,
     @SvelteRender.Pkg15Components07.during_init_anywhere⟩
  contextOutside :=
    ⟨@SvelteRender.Integ.handlers_throw,
     @SvelteRender.Integ.mountW_cur⟩

/-- `setContext` in the client runtime (sec-context-requirements). -/
structure ClientSetContext : Prop where
  /-- context.set -/
  contextSet :
    type_of% @SvelteRender.Comp.mount_read ∧
    type_of% @SvelteRender.Comp.cget_applySets ∧
    type_of% @SvelteRender.Integ.xmount_read ∧
    type_of% @SvelteRender.Upd.machine_flush_reads ∧
    type_of% @SvelteRender.Integ.mount_flush_log
  /-- context.set.returns -/
  contextSetReturns :
    type_of% @SvelteRender.Pkg15Components06.set_returns ∧
    type_of% @SvelteRender.Pkg15Components06.set_only ∧
    type_of% @SvelteRender.Pkg15Components06.create_set
  /-- context.set.own-component -/
  contextSetOwnComponent :
    type_of% @SvelteRender.Comp.runScript_read ∧
    type_of% @SvelteRender.Comp.mount_read ∧
    type_of% @SvelteRender.Integ.get_after_set ∧
    type_of% @SvelteRender.Integ.mount_flush_log
  /-- context.set.no-effect-on-ancestors -/
  contextSetNoEffectOnAncestors :
    type_of% @SvelteRender.Comp.mount_read ∧
    type_of% @SvelteRender.Integ.xmount_read ∧
    type_of% @SvelteRender.Upd.machine_store ∧
    type_of% @SvelteRender.Upd.machine_flush_reads
  /-- context.set.after-init -/
  contextSetAfterInit :
    type_of% @SvelteRender.Pkg15Components07.set_async ∧
    type_of% @SvelteRender.Pkg15Components07.set_after_init ∧
    type_of% @SvelteRender.Pkg15Components07.set_during_init ∧
    type_of% @SvelteRender.Pkg15Components07.set_sync ∧
    type_of% @SvelteRender.Pkg15Components07.set_outside ∧
    type_of% @SvelteRender.Pkg15Components07.running_plain ∧
    type_of% @SvelteRender.Pkg15Components07.initialized

/-- The model of `setContext` satisfies these requirements. -/
theorem ClientSetContext.holds : ClientSetContext where
  contextSet :=
    ⟨@SvelteRender.Comp.mount_read,
     @SvelteRender.Comp.cget_applySets,
     @SvelteRender.Integ.xmount_read,
     @SvelteRender.Upd.machine_flush_reads,
     @SvelteRender.Integ.mount_flush_log⟩
  contextSetReturns :=
    ⟨@SvelteRender.Pkg15Components06.set_returns,
     @SvelteRender.Pkg15Components06.set_only,
     @SvelteRender.Pkg15Components06.create_set⟩
  contextSetOwnComponent :=
    ⟨@SvelteRender.Comp.runScript_read,
     @SvelteRender.Comp.mount_read,
     @SvelteRender.Integ.get_after_set,
     @SvelteRender.Integ.mount_flush_log⟩
  contextSetNoEffectOnAncestors :=
    ⟨@SvelteRender.Comp.mount_read,
     @SvelteRender.Integ.xmount_read,
     @SvelteRender.Upd.machine_store,
     @SvelteRender.Upd.machine_flush_reads⟩
  contextSetAfterInit :=
    ⟨@SvelteRender.Pkg15Components07.set_async,
     @SvelteRender.Pkg15Components07.set_after_init,
     @SvelteRender.Pkg15Components07.set_during_init,
     @SvelteRender.Pkg15Components07.set_sync,
     @SvelteRender.Pkg15Components07.set_outside,
     @SvelteRender.Pkg15Components07.running_plain,
     @SvelteRender.Pkg15Components07.initialized⟩

/-- `hasContext` in the client runtime (sec-context-requirements). -/
structure ClientHasContext : Prop where
  /-- context.has -/
  contextHas :
    type_of% @SvelteRender.Comp.mount_read ∧
    type_of% @SvelteRender.Comp.has_applySets ∧
    type_of% @SvelteRender.Upd.machine_flush_reads ∧
    type_of% @SvelteRender.Integ.mount_flush_log

/-- The model of `hasContext` satisfies these requirements. -/
theorem ClientHasContext.holds : ClientHasContext where
  contextHas :=
    ⟨@SvelteRender.Comp.mount_read,
     @SvelteRender.Comp.has_applySets,
     @SvelteRender.Upd.machine_flush_reads,
     @SvelteRender.Integ.mount_flush_log⟩

/-- `getAllContexts` in the client runtime (sec-context-requirements). -/
structure ClientGetAllContexts : Prop where
  /-- context.all -/
  contextAll :
    type_of% @SvelteRender.Pkg15Components06.all_entries ∧
    type_of% @SvelteRender.Pkg15Components06.all_order ∧
    type_of% @SvelteRender.Pkg15Components06.all_inherited_first ∧
    type_of% @SvelteRender.Pkg15Components06.inv_run

/-- The model of `getAllContexts` satisfies these requirements. -/
theorem ClientGetAllContexts.holds : ClientGetAllContexts where
  contextAll :=
    ⟨@SvelteRender.Pkg15Components06.all_entries,
     @SvelteRender.Pkg15Components06.all_order,
     @SvelteRender.Pkg15Components06.all_inherited_first,
     @SvelteRender.Pkg15Components06.inv_run⟩

/-- `createContext` in the client runtime (sec-context-requirements). -/
structure ClientCreateContext : Prop where
  /-- context.create -/
  contextCreate :
    type_of% @SvelteRender.Pkg15Components06.create_result ∧
    type_of% @SvelteRender.Pkg15Components06.elements ∧
    type_of% @SvelteRender.Pkg15Components06.create_fresh ∧
    type_of% @SvelteRender.Pkg15Components06.create_distinct ∧
    type_of% @SvelteRender.Pkg15Components06.created_persists ∧
    type_of% @SvelteRender.Pkg15Components06.key_secret
  /-- context.create.key -/
  contextCreateKey :
    type_of% @SvelteRender.Comp.createMany_nodup ∧
    type_of% @SvelteRender.Comp.ctxGet_set_other
  /-- context.create.set -/
  contextCreateSet :
    type_of% @SvelteRender.Pkg15Components06.create_set ∧
    type_of% @SvelteRender.Pkg15Components06.elements ∧
    type_of% @SvelteRender.Pkg15Components06.created_persists
  /-- context.create.get -/
  contextCreateGet :
    type_of% @SvelteRender.Pkg15Components06.create_get ∧
    type_of% @SvelteRender.Pkg15Components06.elements ∧
    type_of% @SvelteRender.Pkg15Components06.created_persists ∧
    type_of% @SvelteRender.Pkg15Components06.nearest_set
  /-- context.create.has -/
  contextCreateHas :
    type_of% @SvelteRender.Pkg15Components06.create_has ∧
    type_of% @SvelteRender.Pkg15Components06.elements ∧
    type_of% @SvelteRender.Pkg15Components06.created_persists
  /-- context.create.missing -/
  contextCreateMissing :
    type_of% @SvelteRender.Pkg15Components06.create_missing ∧
    type_of% @SvelteRender.Pkg15Components06.elements ∧
    type_of% @SvelteRender.Pkg15Components06.created_persists

/-- The model of `createContext` satisfies these requirements. -/
theorem ClientCreateContext.holds : ClientCreateContext where
  contextCreate :=
    ⟨@SvelteRender.Pkg15Components06.create_result,
     @SvelteRender.Pkg15Components06.elements,
     @SvelteRender.Pkg15Components06.create_fresh,
     @SvelteRender.Pkg15Components06.create_distinct,
     @SvelteRender.Pkg15Components06.created_persists,
     @SvelteRender.Pkg15Components06.key_secret⟩
  contextCreateKey :=
    ⟨@SvelteRender.Comp.createMany_nodup,
     @SvelteRender.Comp.ctxGet_set_other⟩
  contextCreateSet :=
    ⟨@SvelteRender.Pkg15Components06.create_set,
     @SvelteRender.Pkg15Components06.elements,
     @SvelteRender.Pkg15Components06.created_persists⟩
  contextCreateGet :=
    ⟨@SvelteRender.Pkg15Components06.create_get,
     @SvelteRender.Pkg15Components06.elements,
     @SvelteRender.Pkg15Components06.created_persists,
     @SvelteRender.Pkg15Components06.nearest_set⟩
  contextCreateHas :=
    ⟨@SvelteRender.Pkg15Components06.create_has,
     @SvelteRender.Pkg15Components06.elements,
     @SvelteRender.Pkg15Components06.created_persists⟩
  contextCreateMissing :=
    ⟨@SvelteRender.Pkg15Components06.create_missing,
     @SvelteRender.Pkg15Components06.elements,
     @SvelteRender.Pkg15Components06.created_persists⟩

/-- `hydrate` in the client runtime (sec-hydrate-requirements). -/
structure ClientHydrate : Prop where
  /-- api.hydrate.adopt -/
  apiHydrateAdopt :
    type_of% @SvelteSSR.SpecM.ssr_hydrate ∧
    type_of% @SvelteSSR.SpecM.ssr_hydrate_all ∧
    type_of% @SvelteSSR.SpecInt.ref_ssr_hydrate_all ∧
    type_of% @SvelteSSR.SpecM.hydrate_ssr ∧
    type_of% @SvelteSSR.R1822St.hydrate_store ∧
    type_of% @SvelteSSR.R1822St.hydrate_run_store
  /-- api.hydrate.interactive -/
  apiHydrateInteractive :
    type_of% @SvelteSSR.R1822St.hydrate_store ∧
    type_of% @SvelteSSR.R1822St.hydrate_run_store ∧
    type_of% @SvelteSSR.hydrate_update ∧
    type_of% @SvelteSSR.hydrate_then_updates
  /-- api.hydrate.returns -/
  apiHydrateReturns :
    type_of% @SvelteSSR.Pkg18SsrHydration06.returns_live ∧
    type_of% @SvelteSSR.Pkg18SsrHydration06.ret_read ∧
    type_of% @SvelteSSR.Pkg18SsrHydration06.ret_set ∧
    type_of% @SvelteSSR.Pkg18SsrHydration06.ret_init
  /-- api.hydrate.options -/
  apiHydrateOptions :
    type_of% @SvelteSSR.Pkg18SsrHydration06.hydrate_as_mount ∧
    type_of% @SvelteSSR.Pkg18SsrHydration06.hydrate_error_as_mount ∧
    type_of% @SvelteSSR.Pkg18SsrHydration06.recover_as_mount ∧
    type_of% @SvelteSSR.Pkg18SsrHydration06.hydrate_boundary_error ∧
    type_of% @SvelteSSR.Pkg18SsrHydration06.settle_events ∧
    type_of% @SvelteSSR.Pkg18SsrHydration06.ret_prop ∧
    type_of% @SvelteSSR.Pkg18SsrHydration06.ret_ctx ∧
    type_of% @SvelteSSR.Pkg18SsrHydration06.hydrate_boundary ∧
    type_of% @SvelteSSR.Pkg18SsrHydration06.hydrate_boundary_steps
  /-- api.hydrate.recover-intro -/
  apiHydrateRecoverIntro :
    type_of% @SvelteSSR.Pkg18SsrHydration04.recovered ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.recovers ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.qL_intros
  /-- api.hydrate.surrounding -/
  apiHydrateSurrounding :
    type_of% @SvelteSSR.SpecM.hydrate_ssr_kids ∧
    type_of% @SvelteSSR.SpecM.hydrate_ssr ∧
    type_of% @SvelteSSR.R1822St.hydrate_store
  /-- api.hydrate.no-output -/
  apiHydrateNoOutput :
    type_of% @SvelteSSR.Pkg18SsrHydration04.Failed.no_marker ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.recovered ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.recovered_throws ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.recovers
  /-- api.hydrate.no-output-no-recover -/
  apiHydrateNoOutputNoRecover :
    type_of% @SvelteSSR.Pkg18SsrHydration04.Failed.no_marker ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.not_recovered
  /-- api.hydrate.mismatch-recover -/
  apiHydrateMismatchRecover :
    type_of% @SvelteSSR.Pkg18SsrHydration04.trailing_total ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.Failed.srv_trailing ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.wrong_node ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.recovered ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.recovered_unmount ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.ssr_trailing
  /-- api.hydrate.recover-cleanup -/
  apiHydrateRecoverCleanup :
    type_of% @SvelteSSR.Pkg18SsrHydration04.recovered ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.hydrate_failed ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.dispatch_eq ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.attempt_destroyed ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.gone_step ∧
    type_of% @SvelteSSR.Pkg00Front31.run_hydrate ∧
    type_of% @SvelteSSR.Pkg00Front31.run_refused
  /-- api.hydrate.mismatch-no-recover -/
  apiHydrateMismatchNoRecover :
    type_of% @SvelteSSR.Pkg18SsrHydration04.trailing_total ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.Failed.srv_trailing ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.wrong_node ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.not_recovered ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.ssr_trailing
  /-- api.hydrate.mismatch-async -/
  apiHydrateMismatchAsync :
    type_of% @SvelteSSR.Pkg18SsrHydration04.settle_mismatch ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.good_task ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.claimTask_trailing ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.claimTask_wrong ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.create_ok ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.hydrate_good ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.settle_good ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.settleAll_good
  /-- api.hydrate.user-exception -/
  apiHydrateUserException :
    type_of% @SvelteSSR.Pkg18SsrHydration04.Failed.srv_user ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.recovered ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.recovered_throws ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.hydrateRoot_srv
  /-- api.hydrate.user-exception-no-recover -/
  apiHydrateUserExceptionNoRecover :
    type_of% @SvelteSSR.Pkg18SsrHydration04.Failed.srv_user ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.not_recovered
  /-- api.hydrate.svelte-error -/
  apiHydrateSvelteError :
    type_of% @SvelteSSR.Pkg18SsrHydration04.svelte_error ∧
    type_of% @SvelteSSR.Pkg18SsrHydration04.svelte_error_srv

/-- The model of `hydrate` satisfies these requirements. -/
theorem ClientHydrate.holds : ClientHydrate where
  apiHydrateAdopt :=
    ⟨@SvelteSSR.SpecM.ssr_hydrate,
     @SvelteSSR.SpecM.ssr_hydrate_all,
     @SvelteSSR.SpecInt.ref_ssr_hydrate_all,
     @SvelteSSR.SpecM.hydrate_ssr,
     @SvelteSSR.R1822St.hydrate_store,
     @SvelteSSR.R1822St.hydrate_run_store⟩
  apiHydrateInteractive :=
    ⟨@SvelteSSR.R1822St.hydrate_store,
     @SvelteSSR.R1822St.hydrate_run_store,
     @SvelteSSR.hydrate_update,
     @SvelteSSR.hydrate_then_updates⟩
  apiHydrateReturns :=
    ⟨@SvelteSSR.Pkg18SsrHydration06.returns_live,
     @SvelteSSR.Pkg18SsrHydration06.ret_read,
     @SvelteSSR.Pkg18SsrHydration06.ret_set,
     @SvelteSSR.Pkg18SsrHydration06.ret_init⟩
  apiHydrateOptions :=
    ⟨@SvelteSSR.Pkg18SsrHydration06.hydrate_as_mount,
     @SvelteSSR.Pkg18SsrHydration06.hydrate_error_as_mount,
     @SvelteSSR.Pkg18SsrHydration06.recover_as_mount,
     @SvelteSSR.Pkg18SsrHydration06.hydrate_boundary_error,
     @SvelteSSR.Pkg18SsrHydration06.settle_events,
     @SvelteSSR.Pkg18SsrHydration06.ret_prop,
     @SvelteSSR.Pkg18SsrHydration06.ret_ctx,
     @SvelteSSR.Pkg18SsrHydration06.hydrate_boundary,
     @SvelteSSR.Pkg18SsrHydration06.hydrate_boundary_steps⟩
  apiHydrateRecoverIntro :=
    ⟨@SvelteSSR.Pkg18SsrHydration04.recovered,
     @SvelteSSR.Pkg18SsrHydration04.recovers,
     @SvelteSSR.Pkg18SsrHydration04.qL_intros⟩
  apiHydrateSurrounding :=
    ⟨@SvelteSSR.SpecM.hydrate_ssr_kids,
     @SvelteSSR.SpecM.hydrate_ssr,
     @SvelteSSR.R1822St.hydrate_store⟩
  apiHydrateNoOutput :=
    ⟨@SvelteSSR.Pkg18SsrHydration04.Failed.no_marker,
     @SvelteSSR.Pkg18SsrHydration04.recovered,
     @SvelteSSR.Pkg18SsrHydration04.recovered_throws,
     @SvelteSSR.Pkg18SsrHydration04.recovers⟩
  apiHydrateNoOutputNoRecover :=
    ⟨@SvelteSSR.Pkg18SsrHydration04.Failed.no_marker,
     @SvelteSSR.Pkg18SsrHydration04.not_recovered⟩
  apiHydrateMismatchRecover :=
    ⟨@SvelteSSR.Pkg18SsrHydration04.trailing_total,
     @SvelteSSR.Pkg18SsrHydration04.Failed.srv_trailing,
     @SvelteSSR.Pkg18SsrHydration04.wrong_node,
     @SvelteSSR.Pkg18SsrHydration04.recovered,
     @SvelteSSR.Pkg18SsrHydration04.recovered_unmount,
     @SvelteSSR.Pkg18SsrHydration04.ssr_trailing⟩
  apiHydrateRecoverCleanup :=
    ⟨@SvelteSSR.Pkg18SsrHydration04.recovered,
     @SvelteSSR.Pkg18SsrHydration04.hydrate_failed,
     @SvelteSSR.Pkg18SsrHydration04.dispatch_eq,
     @SvelteSSR.Pkg18SsrHydration04.attempt_destroyed,
     @SvelteSSR.Pkg18SsrHydration04.gone_step,
     @SvelteSSR.Pkg00Front31.run_hydrate,
     @SvelteSSR.Pkg00Front31.run_refused⟩
  apiHydrateMismatchNoRecover :=
    ⟨@SvelteSSR.Pkg18SsrHydration04.trailing_total,
     @SvelteSSR.Pkg18SsrHydration04.Failed.srv_trailing,
     @SvelteSSR.Pkg18SsrHydration04.wrong_node,
     @SvelteSSR.Pkg18SsrHydration04.not_recovered,
     @SvelteSSR.Pkg18SsrHydration04.ssr_trailing⟩
  apiHydrateMismatchAsync :=
    ⟨@SvelteSSR.Pkg18SsrHydration04.settle_mismatch,
     @SvelteSSR.Pkg18SsrHydration04.good_task,
     @SvelteSSR.Pkg18SsrHydration04.claimTask_trailing,
     @SvelteSSR.Pkg18SsrHydration04.claimTask_wrong,
     @SvelteSSR.Pkg18SsrHydration04.create_ok,
     @SvelteSSR.Pkg18SsrHydration04.hydrate_good,
     @SvelteSSR.Pkg18SsrHydration04.settle_good,
     @SvelteSSR.Pkg18SsrHydration04.settleAll_good⟩
  apiHydrateUserException :=
    ⟨@SvelteSSR.Pkg18SsrHydration04.Failed.srv_user,
     @SvelteSSR.Pkg18SsrHydration04.recovered,
     @SvelteSSR.Pkg18SsrHydration04.recovered_throws,
     @SvelteSSR.Pkg18SsrHydration04.hydrateRoot_srv⟩
  apiHydrateUserExceptionNoRecover :=
    ⟨@SvelteSSR.Pkg18SsrHydration04.Failed.srv_user,
     @SvelteSSR.Pkg18SsrHydration04.not_recovered⟩
  apiHydrateSvelteError :=
    ⟨@SvelteSSR.Pkg18SsrHydration04.svelte_error,
     @SvelteSSR.Pkg18SsrHydration04.svelte_error_srv⟩

/-- `fork` in the client runtime (sec-fork). -/
structure ClientFork : Prop where
  /-- async.fork.speculative -/
  asyncForkSpeculative :
    type_of% @SvelteAsync.Full.Pkg08Async06.fork_speculative ∧
    type_of% @SvelteAsync.Full.Pkg08Async06.effects_wait ∧
    type_of% @SvelteAsync.Full.Pkg08Async06.rerun_changed ∧
    type_of% @SvelteAsync.Full.Pkg08Async06.commit_runs
  /-- async.fork.reverted -/
  asyncForkReverted :
    type_of% @SvelteAsync.fork_speculative ∧
    type_of% @SvelteAsync.reach_inv
  /-- async.fork.commit -/
  asyncForkCommit :
    type_of% @SvelteAsync.Full.Pkg08Async05.commit_reads ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.commit_settled ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.commit_overlap ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.commit_unsettled ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.commit_hidden ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.commit_later
  /-- async.fork.commit-promise -/
  asyncForkCommitPromise :
    type_of% @SvelteAsync.Full.Pkg08Async05.promise_fate ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.promise_resolves ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.promise_kept ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.commit_later
  /-- async.fork.commit-order -/
  asyncForkCommitOrder :
    type_of% @SvelteAsync.no_lost_updates ∧
    type_of% @SvelteAsync.reach_inv ∧
    type_of% @SvelteAsync.latest_spec
  /-- async.fork.commit-superseded -/
  asyncForkCommitSuperseded :
    type_of% @SvelteAsync.Full.Pkg08Async05.commit_superseded ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.commit_no_effect ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.superseded_later ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.promise_fate ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.covered_gone ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.commit_superseded_once
  /-- async.fork.commit-again -/
  asyncForkCommitAgain :
    type_of% @SvelteAsync.Full.Pkg08Async05.commit_again ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.promise_fate ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.promise_resolves
  /-- async.fork.discard -/
  asyncForkDiscard :
    type_of% @SvelteAsync.fork_discard
  /-- async.fork.discard-after-commit -/
  asyncForkDiscardAfterCommit :
    type_of% @SvelteAsync.Full.Pkg08Async05.discard_after_commit
  /-- async.fork.commit-discarded -/
  asyncForkCommitDiscarded :
    type_of% @SvelteAsync.Full.Pkg08Async05.commit_discarded ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.promise_fate ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.promise_kept
  /-- async.fork.timing -/
  asyncForkTiming :
    type_of% @SvelteAsync.Full.Pkg08Async05.fork_timing ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.inner_fork_timing ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.effect_fork_timing ∧
    type_of% @SvelteAsync.Full.Pkg08Async05.fork_flushes
  /-- async.fork.throws -/
  asyncForkThrows :
    type_of% @SvelteAsync.Full.Pkg08Async05.fork_throws

/-- The model of `fork` satisfies these requirements. -/
theorem ClientFork.holds : ClientFork where
  asyncForkSpeculative :=
    ⟨@SvelteAsync.Full.Pkg08Async06.fork_speculative,
     @SvelteAsync.Full.Pkg08Async06.effects_wait,
     @SvelteAsync.Full.Pkg08Async06.rerun_changed,
     @SvelteAsync.Full.Pkg08Async06.commit_runs⟩
  asyncForkReverted :=
    ⟨@SvelteAsync.fork_speculative,
     @SvelteAsync.reach_inv⟩
  asyncForkCommit :=
    ⟨@SvelteAsync.Full.Pkg08Async05.commit_reads,
     @SvelteAsync.Full.Pkg08Async05.commit_settled,
     @SvelteAsync.Full.Pkg08Async05.commit_overlap,
     @SvelteAsync.Full.Pkg08Async05.commit_unsettled,
     @SvelteAsync.Full.Pkg08Async05.commit_hidden,
     @SvelteAsync.Full.Pkg08Async05.commit_later⟩
  asyncForkCommitPromise :=
    ⟨@SvelteAsync.Full.Pkg08Async05.promise_fate,
     @SvelteAsync.Full.Pkg08Async05.promise_resolves,
     @SvelteAsync.Full.Pkg08Async05.promise_kept,
     @SvelteAsync.Full.Pkg08Async05.commit_later⟩
  asyncForkCommitOrder :=
    ⟨@SvelteAsync.no_lost_updates,
     @SvelteAsync.reach_inv,
     @SvelteAsync.latest_spec⟩
  asyncForkCommitSuperseded :=
    ⟨@SvelteAsync.Full.Pkg08Async05.commit_superseded,
     @SvelteAsync.Full.Pkg08Async05.commit_no_effect,
     @SvelteAsync.Full.Pkg08Async05.superseded_later,
     @SvelteAsync.Full.Pkg08Async05.promise_fate,
     @SvelteAsync.Full.Pkg08Async05.covered_gone,
     @SvelteAsync.Full.Pkg08Async05.commit_superseded_once⟩
  asyncForkCommitAgain :=
    ⟨@SvelteAsync.Full.Pkg08Async05.commit_again,
     @SvelteAsync.Full.Pkg08Async05.promise_fate,
     @SvelteAsync.Full.Pkg08Async05.promise_resolves⟩
  asyncForkDiscard := @SvelteAsync.fork_discard
  asyncForkDiscardAfterCommit := @SvelteAsync.Full.Pkg08Async05.discard_after_commit
  asyncForkCommitDiscarded :=
    ⟨@SvelteAsync.Full.Pkg08Async05.commit_discarded,
     @SvelteAsync.Full.Pkg08Async05.promise_fate,
     @SvelteAsync.Full.Pkg08Async05.promise_kept⟩
  asyncForkTiming :=
    ⟨@SvelteAsync.Full.Pkg08Async05.fork_timing,
     @SvelteAsync.Full.Pkg08Async05.inner_fork_timing,
     @SvelteAsync.Full.Pkg08Async05.effect_fork_timing,
     @SvelteAsync.Full.Pkg08Async05.fork_flushes⟩
  asyncForkThrows := @SvelteAsync.Full.Pkg08Async05.fork_throws

/-- `hydratable` in the client runtime (sec-hydratable-client). -/
structure ClientHydratable : Prop where
  /-- api.hydratable.client.transferred -/
  apiHydratableClientTransferred :
    type_of% @SvelteSSR.HSer.render_hydrate_ref ∧
    type_of% @SvelteSSR.HSer.render_hydrate_hser ∧
    type_of% @SvelteSSR.HSer.deser_ser_plain
  /-- api.hydratable.client.not-hydrating -/
  apiHydratableClientNotHydrating :
    type_of% @SvelteSSR.Pkg18SsrHydration03.Client.not_hydrating ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.Client.mount_calls ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.Client.flag_agrees ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.Client.hydratingAt_iff
  /-- api.hydratable.client.missing-dev -/
  apiHydratableClientMissingDev :
    type_of% @SvelteSSR.HSer.render_hydrate_missing
  /-- api.hydratable.client.missing-prod -/
  apiHydratableClientMissingProd :
    type_of% @SvelteSSR.HSer.render_hydrate_missing

/-- The model of `hydratable` satisfies these requirements. -/
theorem ClientHydratable.holds : ClientHydratable where
  apiHydratableClientTransferred :=
    ⟨@SvelteSSR.HSer.render_hydrate_ref,
     @SvelteSSR.HSer.render_hydrate_hser,
     @SvelteSSR.HSer.deser_ser_plain⟩
  apiHydratableClientNotHydrating :=
    ⟨@SvelteSSR.Pkg18SsrHydration03.Client.not_hydrating,
     @SvelteSSR.Pkg18SsrHydration03.Client.mount_calls,
     @SvelteSSR.Pkg18SsrHydration03.Client.flag_agrees,
     @SvelteSSR.Pkg18SsrHydration03.Client.hydratingAt_iff⟩
  apiHydratableClientMissingDev := @SvelteSSR.HSer.render_hydrate_missing
  apiHydratableClientMissingProd := @SvelteSSR.HSer.render_hydrate_missing

/-- The eight modifier functions of `svelte/legacy` in the client runtime
    (sec-legacy-modifier-functions). -/
structure ClientModifiers : Prop where
  /-- legacy.api.modifiers -/
  legacyApiModifiers :
    type_of% @SvelteLegacy.LegacyFull.single_modifier ∧
    type_of% @SvelteLegacy.LegacyFull.directive_as_chain
  /-- legacy.api.passive -/
  legacyApiPassive :
    type_of% @SvelteElements.CE.R1920BOpts.action_listener_present ∧
    type_of% @SvelteElements.CE.R1920BOpts.action_listener_called ∧
    type_of% @SvelteElements.CE.R1920BOpts.destroyed_not_called ∧
    type_of% @SvelteElements.CE.R1920BOpts.passive_action_cannot_cancel ∧
    type_of% @SvelteElements.CE.R1920BOpts.nonpassive_action_cancels

/-- The model of the eight modifier functions of `svelte/legacy` satisfies these requirements. -/
theorem ClientModifiers.holds : ClientModifiers where
  legacyApiModifiers :=
    ⟨@SvelteLegacy.LegacyFull.single_modifier,
     @SvelteLegacy.LegacyFull.directive_as_chain⟩
  legacyApiPassive :=
    ⟨@SvelteElements.CE.R1920BOpts.action_listener_present,
     @SvelteElements.CE.R1920BOpts.action_listener_called,
     @SvelteElements.CE.R1920BOpts.destroyed_not_called,
     @SvelteElements.CE.R1920BOpts.passive_action_cannot_cancel,
     @SvelteElements.CE.R1920BOpts.nonpassive_action_cancels⟩

/-- `render` in the server runtime (sec-render-options, sec-render-result). -/
structure ServerRender : Prop where
  /-- api.render.props -/
  apiRenderProps :
    type_of% @SvelteSSR.Pkg18SsrHydration01.render_props ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.rootScope_receives ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.rootScope_total ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.read_output ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.await_output ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.read_complete ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.await_complete
  /-- api.render.props-default -/
  apiRenderPropsDefault :
    type_of% @SvelteSSR.Pkg18SsrHydration01.render_props_default
  /-- api.render.context -/
  apiRenderContext :
    type_of% @SvelteSSR.Pkg18SsrHydration02.context_visible ∧
    type_of% @SvelteSSR.Pkg18SsrHydration02.context_entry ∧
    type_of% @SvelteSSR.Pkg18SsrHydration02.content_ctx ∧
    type_of% @SvelteSSR.Pkg18SsrHydration02.ctx_results
  /-- api.render.context-copy -/
  apiRenderContextCopy :
    type_of% @SvelteSSR.Pkg18SsrHydration02.context_option_unchanged ∧
    type_of% @SvelteSSR.Pkg18SsrHydration02.context_added ∧
    type_of% @SvelteSSR.Pkg18SsrHydration02.context_visible
  /-- api.render.id-prefix -/
  apiRenderIdPrefix :
    type_of% @SvelteReactivity.StateExt.id_prefix ∧
    type_of% @SvelteReactivity.StateExt.idreach_inv
  /-- api.render.id-prefix-invalid -/
  apiRenderIdPrefixInvalid :
    type_of% @SvelteSSR.Pkg18SsrHydration01.render_id_prefix_invalid ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.hasDashDash_iff
  /-- api.render.csp-invalid -/
  apiRenderCspInvalid :
    type_of% @SvelteSSR.Pkg18SsrHydration01.render_csp_invalid
  /-- api.render.result -/
  apiRenderResult :
    type_of% @SvelteSSR.Pkg18SsrHydration01.reads_one_result ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.reads_ok ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.read_output ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.read_complete
  /-- api.render.html-alias -/
  apiRenderHtmlAlias :
    type_of% @SvelteSSR.Pkg18SsrHydration01.html_alias ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.reads_one_result
  /-- api.render.thenable -/
  apiRenderThenable :
    type_of% @SvelteSSR.Pkg18SsrHydration01.then_settles ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.then_await ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.await_output ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.await_complete
  /-- api.render.sync-mode-await -/
  apiRenderSyncModeAwait :
    type_of% @SvelteSSR.Pkg18SsrHydration01.sync_mode_await ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.sync_mode_await_any ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.sync_mode_await_no_async ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.not_suspends
  /-- api.render.html-deprecated -/
  apiRenderHtmlDeprecated :
    type_of% @SvelteSSR.Pkg18SsrHydration01.html_deprecated
  /-- api.render.hashes -/
  apiRenderHashes :
    type_of% @SvelteSSR.Api.render_hashes_empty ∧
    type_of% @SvelteSSR.Hydratable.render_hydratable_none
  /-- api.render.throw -/
  apiRenderThrow :
    type_of% @SvelteSSR.Pkg18SsrHydration02.content_throws ∧
    type_of% @SvelteSSR.Pkg18SsrHydration02.read_throws ∧
    type_of% @SvelteSSR.Pkg18SsrHydration02.await_rejects ∧
    type_of% @SvelteSSR.Pkg18SsrHydration02.content_ok ∧
    type_of% @SvelteSSR.Pkg18SsrHydration02.flight_iff
  /-- api.render.independent -/
  apiRenderIndependent :
    type_of% @SvelteSSR.Pkg18SsrHydration02.render_independent ∧
    type_of% @SvelteSSR.Pkg18SsrHydration02.second_render ∧
    type_of% @SvelteSSR.Pkg18SsrHydration02.rComp_rel

/-- The model of `render` satisfies these requirements. -/
theorem ServerRender.holds : ServerRender where
  apiRenderProps :=
    ⟨@SvelteSSR.Pkg18SsrHydration01.render_props,
     @SvelteSSR.Pkg18SsrHydration01.rootScope_receives,
     @SvelteSSR.Pkg18SsrHydration01.rootScope_total,
     @SvelteSSR.Pkg18SsrHydration01.read_output,
     @SvelteSSR.Pkg18SsrHydration01.await_output,
     @SvelteSSR.Pkg18SsrHydration01.read_complete,
     @SvelteSSR.Pkg18SsrHydration01.await_complete⟩
  apiRenderPropsDefault := @SvelteSSR.Pkg18SsrHydration01.render_props_default
  apiRenderContext :=
    ⟨@SvelteSSR.Pkg18SsrHydration02.context_visible,
     @SvelteSSR.Pkg18SsrHydration02.context_entry,
     @SvelteSSR.Pkg18SsrHydration02.content_ctx,
     @SvelteSSR.Pkg18SsrHydration02.ctx_results⟩
  apiRenderContextCopy :=
    ⟨@SvelteSSR.Pkg18SsrHydration02.context_option_unchanged,
     @SvelteSSR.Pkg18SsrHydration02.context_added,
     @SvelteSSR.Pkg18SsrHydration02.context_visible⟩
  apiRenderIdPrefix :=
    ⟨@SvelteReactivity.StateExt.id_prefix,
     @SvelteReactivity.StateExt.idreach_inv⟩
  apiRenderIdPrefixInvalid :=
    ⟨@SvelteSSR.Pkg18SsrHydration01.render_id_prefix_invalid,
     @SvelteSSR.Pkg18SsrHydration01.hasDashDash_iff⟩
  apiRenderCspInvalid := @SvelteSSR.Pkg18SsrHydration01.render_csp_invalid
  apiRenderResult :=
    ⟨@SvelteSSR.Pkg18SsrHydration01.reads_one_result,
     @SvelteSSR.Pkg18SsrHydration01.reads_ok,
     @SvelteSSR.Pkg18SsrHydration01.read_output,
     @SvelteSSR.Pkg18SsrHydration01.read_complete⟩
  apiRenderHtmlAlias :=
    ⟨@SvelteSSR.Pkg18SsrHydration01.html_alias,
     @SvelteSSR.Pkg18SsrHydration01.reads_one_result⟩
  apiRenderThenable :=
    ⟨@SvelteSSR.Pkg18SsrHydration01.then_settles,
     @SvelteSSR.Pkg18SsrHydration01.then_await,
     @SvelteSSR.Pkg18SsrHydration01.await_output,
     @SvelteSSR.Pkg18SsrHydration01.await_complete⟩
  apiRenderSyncModeAwait :=
    ⟨@SvelteSSR.Pkg18SsrHydration01.sync_mode_await,
     @SvelteSSR.Pkg18SsrHydration01.sync_mode_await_any,
     @SvelteSSR.Pkg18SsrHydration01.sync_mode_await_no_async,
     @SvelteSSR.Pkg18SsrHydration01.not_suspends⟩
  apiRenderHtmlDeprecated := @SvelteSSR.Pkg18SsrHydration01.html_deprecated
  apiRenderHashes :=
    ⟨@SvelteSSR.Api.render_hashes_empty,
     @SvelteSSR.Hydratable.render_hydratable_none⟩
  apiRenderThrow :=
    ⟨@SvelteSSR.Pkg18SsrHydration02.content_throws,
     @SvelteSSR.Pkg18SsrHydration02.read_throws,
     @SvelteSSR.Pkg18SsrHydration02.await_rejects,
     @SvelteSSR.Pkg18SsrHydration02.content_ok,
     @SvelteSSR.Pkg18SsrHydration02.flight_iff⟩
  apiRenderIndependent :=
    ⟨@SvelteSSR.Pkg18SsrHydration02.render_independent,
     @SvelteSSR.Pkg18SsrHydration02.second_render,
     @SvelteSSR.Pkg18SsrHydration02.rComp_rel⟩

/-- `onDestroy` in the server runtime (sec-lifecycle-requirements). -/
structure ServerOnDestroy : Prop where
  /-- lifecycle.ondestroy.server -/
  lifecycleOndestroyServer :
    type_of% @SvelteLegacy.LegacyFull.ELIntServer.visit_post ∧
    type_of% @SvelteLegacy.LegacyFull.ELIntServer.server_order ∧
    type_of% @SvelteLegacy.LegacyFull.ELIntServer.server_render

/-- The model of `onDestroy` satisfies these requirements. -/
theorem ServerOnDestroy.holds : ServerOnDestroy where
  lifecycleOndestroyServer :=
    ⟨@SvelteLegacy.LegacyFull.ELIntServer.visit_post,
     @SvelteLegacy.LegacyFull.ELIntServer.server_order,
     @SvelteLegacy.LegacyFull.ELIntServer.server_render⟩

/-- `fork` in the server runtime (sec-async-fork-server). -/
structure ServerFork : Prop where
  /-- async.fork.server -/
  asyncForkServer :
    type_of% @SvelteSSR.Pkg08Async09.calls_throws ∧
    type_of% @SvelteSSR.Pkg08Async09.fork_script ∧
    type_of% @SvelteSSR.Pkg08Async09.fork_template ∧
    type_of% @SvelteSSR.Pkg08Async09.fork_read ∧
    type_of% @SvelteSSR.Pkg08Async09.fork_awaited ∧
    type_of% @SvelteSSR.Pkg08Async09.fork_read_script

/-- The model of `fork` satisfies these requirements. -/
theorem ServerFork.holds : ServerFork where
  asyncForkServer :=
    ⟨@SvelteSSR.Pkg08Async09.calls_throws,
     @SvelteSSR.Pkg08Async09.fork_script,
     @SvelteSSR.Pkg08Async09.fork_template,
     @SvelteSSR.Pkg08Async09.fork_read,
     @SvelteSSR.Pkg08Async09.fork_awaited,
     @SvelteSSR.Pkg08Async09.fork_read_script⟩

/-- `hydratable` in the server runtime (sec-serializehydratables, sec-hydratable-csp). -/
structure ServerHydratable : Prop where
  /-- api.hydratable.server.value -/
  apiHydratableServerValue :
    type_of% @SvelteSSR.Pkg18SsrHydration03.first_call ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.throwing_call ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.call_logged ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.first_call_table ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.entry_iff ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.throwing_call_keeps
  /-- api.hydratable.server.same-key -/
  apiHydratableServerSameKey :
    type_of% @SvelteSSR.HSer.srvRun_entry ∧
    type_of% @SvelteSSR.HSer.srvRunR_some
  /-- api.hydratable.server.same-key-throws -/
  apiHydratableServerSameKeyThrows :
    type_of% @SvelteSSR.Hydratable.srv_same_key_throws
  /-- api.hydratable.server.clobbering -/
  apiHydratableServerClobbering :
    type_of% @SvelteSSR.Pkg18SsrHydration03.clobbering ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.clobbering_fails ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.tser_differ_iff ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.clobbering_code ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.content_error
  /-- api.hydratable.server.clobbering-equal -/
  apiHydratableServerClobberingEqual :
    type_of% @SvelteSSR.HSer.render_fails_iff ∧
    type_of% @SvelteSSR.HSer.ser_eq_iff ∧
    type_of% @SvelteSSR.HSer.ser_same_time
  /-- api.hydratable.server.context -/
  apiHydratableServerContext :
    type_of% @SvelteSSR.Pkg18SsrHydration03.context_required ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.context_throws ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.owner_none
  /-- api.hydratable.server.async-context -/
  apiHydratableServerAsyncContext :
    type_of% @SvelteSSR.Pkg18SsrHydration03.async_context ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.await_suspends ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.task_waits ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.task_call ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.awaited_unfinished ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.owner_some
  /-- api.hydratable.server.isolation -/
  apiHydratableServerIsolation :
    type_of% @SvelteSSR.Pkg18SsrHydration03.isolation ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.isolation_values ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.isolation_two
  /-- api.hydratable.server.script -/
  apiHydratableServerScript :
    type_of% @SvelteSSR.Hydratable.render_hydratable_script ∧
    type_of% @SvelteSSR.Hydratable.render_hydratable_none ∧
    type_of% @SvelteSSR.Hydratable.script_parse ∧
    type_of% @SvelteSSR.HSer.transfer_hser ∧
    type_of% @SvelteSSR.core_render_hydratables
  /-- api.hydratable.server.promise -/
  apiHydratableServerPromise :
    type_of% @SvelteSSR.HSer.transfer_render_ok ∧
    type_of% @SvelteSSR.HSer.deser_ser ∧
    type_of% @SvelteSSR.HSer.rejFree_settled
  /-- api.hydratable.server.rejected -/
  apiHydratableServerRejected :
    type_of% @SvelteSSR.Hydratable.render_hydratable_rejected ∧
    type_of% @SvelteSSR.Hydratable.serialize_failed
  /-- api.hydratable.server.unserializable -/
  apiHydratableServerUnserializable :
    type_of% @SvelteSSR.HSer.ser_none_iff ∧
    type_of% @SvelteSSR.Hydratable.srv_unserializable ∧
    type_of% @SvelteSSR.HSer.srvRun_missing
  /-- api.hydratable.server.unserializable-promise -/
  apiHydratableServerUnserializablePromise :
    type_of% @SvelteSSR.HSer.ser_none_iff ∧
    type_of% @SvelteSSR.Hydratable.srv_first ∧
    type_of% @SvelteSSR.Hydratable.render_hydratable_rejected
  /-- api.hydratable.server.unresolved -/
  apiHydratableServerUnresolved :
    type_of% @SvelteSSR.Pkg18SsrHydration03.unresolved_warnings ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.unresolved_iff ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.unsettled_iff ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.unresolved_waits ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.unresolved_out ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.content_produced ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.content_table ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.content_kept ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.content_moment ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.content_fixed ∧
    type_of% @SvelteSSR.Pkg18SsrHydration03.content_error
  /-- api.hydratable.server.escape -/
  apiHydratableServerEscape :
    type_of% @SvelteSSR.Hydratable.script_no_lt ∧
    type_of% @SvelteSSR.Hydratable.script_no_end ∧
    type_of% @SvelteSSR.Hydratable.script_parse ∧
    type_of% @SvelteSSR.HSer.hser_lawful
  /-- api.hydratable.csp.nonce -/
  apiHydratableCspNonce :
    type_of% @SvelteSSR.Pkg18SsrHydration01.csp_nonce
  /-- api.hydratable.csp.nonce-empty -/
  apiHydratableCspNonceEmpty :
    type_of% @SvelteSSR.Pkg18SsrHydration01.csp_nonce_empty
  /-- api.hydratable.csp.hash -/
  apiHydratableCspHash :
    type_of% @SvelteSSR.Pkg18SsrHydration01.csp_hash ∧
    type_of% @SvelteSSR.Pkg18SsrHydration01.unbase64_base64
  /-- api.hydratable.csp.none -/
  apiHydratableCspNone :
    type_of% @SvelteSSR.Pkg18SsrHydration01.csp_none

/-- The model of `hydratable` satisfies these requirements. -/
theorem ServerHydratable.holds : ServerHydratable where
  apiHydratableServerValue :=
    ⟨@SvelteSSR.Pkg18SsrHydration03.first_call,
     @SvelteSSR.Pkg18SsrHydration03.throwing_call,
     @SvelteSSR.Pkg18SsrHydration03.call_logged,
     @SvelteSSR.Pkg18SsrHydration03.first_call_table,
     @SvelteSSR.Pkg18SsrHydration03.entry_iff,
     @SvelteSSR.Pkg18SsrHydration03.throwing_call_keeps⟩
  apiHydratableServerSameKey :=
    ⟨@SvelteSSR.HSer.srvRun_entry,
     @SvelteSSR.HSer.srvRunR_some⟩
  apiHydratableServerSameKeyThrows := @SvelteSSR.Hydratable.srv_same_key_throws
  apiHydratableServerClobbering :=
    ⟨@SvelteSSR.Pkg18SsrHydration03.clobbering,
     @SvelteSSR.Pkg18SsrHydration03.clobbering_fails,
     @SvelteSSR.Pkg18SsrHydration03.tser_differ_iff,
     @SvelteSSR.Pkg18SsrHydration03.clobbering_code,
     @SvelteSSR.Pkg18SsrHydration03.content_error⟩
  apiHydratableServerClobberingEqual :=
    ⟨@SvelteSSR.HSer.render_fails_iff,
     @SvelteSSR.HSer.ser_eq_iff,
     @SvelteSSR.HSer.ser_same_time⟩
  apiHydratableServerContext :=
    ⟨@SvelteSSR.Pkg18SsrHydration03.context_required,
     @SvelteSSR.Pkg18SsrHydration03.context_throws,
     @SvelteSSR.Pkg18SsrHydration03.owner_none⟩
  apiHydratableServerAsyncContext :=
    ⟨@SvelteSSR.Pkg18SsrHydration03.async_context,
     @SvelteSSR.Pkg18SsrHydration03.await_suspends,
     @SvelteSSR.Pkg18SsrHydration03.task_waits,
     @SvelteSSR.Pkg18SsrHydration03.task_call,
     @SvelteSSR.Pkg18SsrHydration03.awaited_unfinished,
     @SvelteSSR.Pkg18SsrHydration03.owner_some⟩
  apiHydratableServerIsolation :=
    ⟨@SvelteSSR.Pkg18SsrHydration03.isolation,
     @SvelteSSR.Pkg18SsrHydration03.isolation_values,
     @SvelteSSR.Pkg18SsrHydration03.isolation_two⟩
  apiHydratableServerScript :=
    ⟨@SvelteSSR.Hydratable.render_hydratable_script,
     @SvelteSSR.Hydratable.render_hydratable_none,
     @SvelteSSR.Hydratable.script_parse,
     @SvelteSSR.HSer.transfer_hser,
     @SvelteSSR.core_render_hydratables⟩
  apiHydratableServerPromise :=
    ⟨@SvelteSSR.HSer.transfer_render_ok,
     @SvelteSSR.HSer.deser_ser,
     @SvelteSSR.HSer.rejFree_settled⟩
  apiHydratableServerRejected :=
    ⟨@SvelteSSR.Hydratable.render_hydratable_rejected,
     @SvelteSSR.Hydratable.serialize_failed⟩
  apiHydratableServerUnserializable :=
    ⟨@SvelteSSR.HSer.ser_none_iff,
     @SvelteSSR.Hydratable.srv_unserializable,
     @SvelteSSR.HSer.srvRun_missing⟩
  apiHydratableServerUnserializablePromise :=
    ⟨@SvelteSSR.HSer.ser_none_iff,
     @SvelteSSR.Hydratable.srv_first,
     @SvelteSSR.Hydratable.render_hydratable_rejected⟩
  apiHydratableServerUnresolved :=
    ⟨@SvelteSSR.Pkg18SsrHydration03.unresolved_warnings,
     @SvelteSSR.Pkg18SsrHydration03.unresolved_iff,
     @SvelteSSR.Pkg18SsrHydration03.unsettled_iff,
     @SvelteSSR.Pkg18SsrHydration03.unresolved_waits,
     @SvelteSSR.Pkg18SsrHydration03.unresolved_out,
     @SvelteSSR.Pkg18SsrHydration03.content_produced,
     @SvelteSSR.Pkg18SsrHydration03.content_table,
     @SvelteSSR.Pkg18SsrHydration03.content_kept,
     @SvelteSSR.Pkg18SsrHydration03.content_moment,
     @SvelteSSR.Pkg18SsrHydration03.content_fixed,
     @SvelteSSR.Pkg18SsrHydration03.content_error⟩
  apiHydratableServerEscape :=
    ⟨@SvelteSSR.Hydratable.script_no_lt,
     @SvelteSSR.Hydratable.script_no_end,
     @SvelteSSR.Hydratable.script_parse,
     @SvelteSSR.HSer.hser_lawful⟩
  apiHydratableCspNonce := @SvelteSSR.Pkg18SsrHydration01.csp_nonce
  apiHydratableCspNonceEmpty := @SvelteSSR.Pkg18SsrHydration01.csp_nonce_empty
  apiHydratableCspHash :=
    ⟨@SvelteSSR.Pkg18SsrHydration01.csp_hash,
     @SvelteSSR.Pkg18SsrHydration01.unbase64_base64⟩
  apiHydratableCspNone := @SvelteSSR.Pkg18SsrHydration01.csp_none

/-- `createRenderer` in the server runtime (sec-custom-renderer-module-resolution). -/
structure ServerCreateRenderer : Prop where
  /-- renderer.server.module-stub -/
  rendererServerModuleStub :
    type_of% @SvelteElements.Pkg22CustomRenderers01.createRenderer_server

/-- The model of `createRenderer` satisfies these requirements. -/
theorem ServerCreateRenderer.holds : ServerCreateRenderer where
  rendererServerModuleStub := @SvelteElements.Pkg22CustomRenderers01.createRenderer_server

/-- What the clauses of this document require of an export, on the model of it. An export without a
    structure is false here, so nothing can be claimed for it by omission. -/
def Behaves : Side → String → String → Prop
  | .client, "svelte", "flushSync" => ClientFlushSync
  | .client, "svelte", "tick" => ClientTick
  | .client, "svelte", "settled" => ClientSettled
  | .client, "svelte", "untrack" => ClientUntrack
  | .client, "svelte", "onMount" => ClientOnMount
  | .client, "svelte", "onDestroy" => ClientOnDestroy
  | .client, "svelte", "getContext" => ClientGetContext
  | .client, "svelte", "setContext" => ClientSetContext
  | .client, "svelte", "hasContext" => ClientHasContext
  | .client, "svelte", "getAllContexts" => ClientGetAllContexts
  | .client, "svelte", "createContext" => ClientCreateContext
  | .client, "svelte", "hydrate" => ClientHydrate
  | .client, "svelte", "fork" => ClientFork
  | .client, "svelte", "hydratable" => ClientHydratable
  | .client, "svelte/legacy", "preventDefault" => ClientModifiers
  | .client, "svelte/legacy", "stopPropagation" => ClientModifiers
  | .client, "svelte/legacy", "stopImmediatePropagation" => ClientModifiers
  | .client, "svelte/legacy", "self" => ClientModifiers
  | .client, "svelte/legacy", "trusted" => ClientModifiers
  | .client, "svelte/legacy", "once" => ClientModifiers
  | .client, "svelte/legacy", "passive" => ClientModifiers
  | .client, "svelte/legacy", "nonpassive" => ClientModifiers
  | .server, "svelte/server", "render" => ServerRender
  | .server, "svelte", "onDestroy" => ServerOnDestroy
  | .server, "svelte", "fork" => ServerFork
  | .server, "svelte", "hydratable" => ServerHydratable
  | .server, "svelte/renderer", "createRenderer" => ServerCreateRenderer
  | _, _, _ => False

/-- The exports for which every requirement that their clauses state for the side is proved, with
    their modules. -/
def specified : Side → List (String × String)
  | .client => [("svelte", "flushSync"), ("svelte", "tick"), ("svelte", "settled"), ("svelte", "untrack"),
      ("svelte", "onMount"), ("svelte", "onDestroy"), ("svelte", "getContext"), ("svelte", "setContext"),
      ("svelte", "hasContext"), ("svelte", "getAllContexts"), ("svelte", "createContext"),
      ("svelte", "hydrate"), ("svelte", "fork"), ("svelte", "hydratable"),
      ("svelte/legacy", "preventDefault"), ("svelte/legacy", "stopPropagation"),
      ("svelte/legacy", "stopImmediatePropagation"), ("svelte/legacy", "self"),
      ("svelte/legacy", "trusted"), ("svelte/legacy", "once"), ("svelte/legacy", "passive"),
      ("svelte/legacy", "nonpassive")]
  | .server => [("svelte/server", "render"), ("svelte", "onDestroy"), ("svelte", "fork"),
      ("svelte", "hydratable"), ("svelte/renderer", "createRenderer")]

/-- Every export of `specified` is in the table of sec-conformance-runtime-exports. -/
theorem specified_listed (s : Side) :
    ∀ e ∈ specified s, ∃ r ∈ table, r.spec = e.1 ∧ e.2 ∈ r.names := by
  cases s <;> decide

/-- conformance.runtime.exports, for the exports of `specified`: under all conditions that select the side,
    `import { x } from spec` gives a function, and the model of this function on this side satisfies
    every requirement that the clauses of the export state for it. -/
theorem exports_behave (s : Side) (cs : List String) (hc : s.Conditions cs) :
    ∀ e ∈ specified s, typeofExport reference cs e.1 e.2 = some "function" ∧ Behaves s e.1 e.2 := by
  have ht : "types" ∉ cs := by cases s <;> exact hc.2.2
  have hf : ∀ e ∈ specified s, typeofExport reference cs e.1 e.2 = some "function" := by
    intro e he
    obtain ⟨r, hr, h1, h2⟩ := specified_listed s e he
    obtain ⟨ns, _, h3⟩ := table_exports cs ht [r.profile] r.profile (by cases r.profile <;> decide) r hr rfl
    exact h1 ▸ (h3 e.2 h2).2
  refine fun e he => ⟨hf e he, ?_⟩
  cases s <;> simp only [specified, List.mem_cons, List.not_mem_nil, or_false] at he
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ClientFlushSync.holds
    · exact ClientTick.holds
    · exact ClientSettled.holds
    · exact ClientUntrack.holds
    · exact ClientOnMount.holds
    · exact ClientOnDestroy.holds
    · exact ClientGetContext.holds
    · exact ClientSetContext.holds
    · exact ClientHasContext.holds
    · exact ClientGetAllContexts.holds
    · exact ClientCreateContext.holds
    · exact ClientHydrate.holds
    · exact ClientFork.holds
    · exact ClientHydratable.holds
    · exact ClientModifiers.holds
    · exact ClientModifiers.holds
    · exact ClientModifiers.holds
    · exact ClientModifiers.holds
    · exact ClientModifiers.holds
    · exact ClientModifiers.holds
    · exact ClientModifiers.holds
    · exact ClientModifiers.holds
  · rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ServerRender.holds
    · exact ServerOnDestroy.holds
    · exact ServerFork.holds
    · exact ServerHydratable.holds
    · exact ServerCreateRenderer.holds

/-- The exports of the table without a structure, with the requirements that no theorem states for the
    side yet. `accounted` shows that no export is in neither list. The entry
    "conformance.runtime.exports" stands for behavior that no other requirement states for the side:
    `render` where the condition `browser` is set, and `createClassComponent` on the server. -/
def pending : Side → List (String × String × List String)
  | .client => [
      ("svelte", "mount", ["component.mount.target", "component.mount.anchor", "component.mount.intro",
        "component.mount.returns", "context.mount-option"]),
      ("svelte", "unmount", ["component.unmount", "component.unmount.no-residue", "component.unmount.promise",
        "component.unmount.outro", "component.unmount.outro-none", "component.unmount.not-mounted"]),
      ("svelte", "createRawSnippet", ["snippet.raw.render", "snippet.raw.getters", "snippet.raw.setup",
        "snippet.raw.teardown", "snippet.raw.not-reactive", "snippet.raw.single-element",
        "snippet.raw.hydrate"]),
      ("svelte", "getAbortSignal", ["reactivity.abort.same-run", "reactivity.abort.rerun",
        "reactivity.abort.destroy", "async.abort.effect"]),
      ("svelte", "createEventDispatcher", ["legacy.dispatcher.dispatch", "legacy.dispatcher.options",
        "legacy.dispatcher.outside"]),
      ("svelte", "beforeUpdate", ["legacy.lifecycle.triggers", "legacy.lifecycle.store",
        "legacy.lifecycle.update-signals", "legacy.lifecycle.immutable-props", "legacy.lifecycle.self-write"]),
      ("svelte", "afterUpdate", ["legacy.lifecycle.triggers", "legacy.lifecycle.store",
        "legacy.lifecycle.update-signals", "legacy.lifecycle.immutable-props", "legacy.lifecycle.self-write"]),
      ("svelte/server", "render", ["conformance.runtime.exports"]),
      ("svelte/legacy", "asClassComponent", ["legacy.api.as-class-component"]),
      ("svelte/legacy", "createClassComponent", ["legacy.api.create-class-component",
        "legacy.api.create-class-component-sync", "legacy.api.v4.set", "legacy.api.v4.on",
        "legacy.api.v4.destroy"]),
      ("svelte/legacy", "run", ["legacy.api.run"]),
      ("svelte/legacy", "handlers", ["legacy.api.handlers"]),
      ("svelte/legacy", "createBubbler", ["legacy.api.create-bubbler"]),
      ("svelte/renderer", "createRenderer", ["renderer.interface.operations"])]
  | .server => [
      ("svelte", "mount", ["component.mount.server"]),
      ("svelte", "unmount", ["component.mount.server"]),
      ("svelte", "flushSync", ["reactivity.server.flushsync"]),
      ("svelte", "tick", ["reactivity.server.tick"]),
      ("svelte", "settled", ["reactivity.server.settled"]),
      ("svelte", "untrack", ["reactivity.server.untrack"]),
      ("svelte", "onMount", ["lifecycle.onmount.server"]),
      ("svelte", "getContext", ["context.get", "context.get.missing", "context.get.nearest", "context.outside",
        "context.key", "context.parent.render-tree"]),
      ("svelte", "setContext", ["context.set", "context.set.returns", "context.set.own-component",
        "context.set.no-effect-on-ancestors", "context.outside", "async.script.set-context"]),
      ("svelte", "hasContext", ["context.has", "context.outside", "context.key", "context.parent.render-tree"]),
      ("svelte", "getAllContexts", ["context.all", "context.outside", "context.key",
        "context.parent.render-tree"]),
      ("svelte", "createContext", ["context.create", "context.create.key", "context.create.set",
        "context.create.get", "context.create.has", "context.create.missing"]),
      ("svelte", "createRawSnippet", ["snippet.raw.server"]),
      ("svelte", "getAbortSignal", ["reactivity.server.abort-signal"]),
      ("svelte", "hydrate", ["component.mount.server"]),
      ("svelte", "createEventDispatcher", ["legacy.dispatcher.server"]),
      ("svelte", "beforeUpdate", ["legacy.lifecycle.server"]),
      ("svelte", "afterUpdate", ["legacy.lifecycle.server"]),
      ("svelte/legacy", "asClassComponent", ["legacy.api.render", "legacy.api.render.options",
        "legacy.api.render.async"]),
      ("svelte/legacy", "createClassComponent", ["conformance.runtime.exports"]),
      ("svelte/legacy", "run", ["legacy.api.run"]),
      ("svelte/legacy", "handlers", ["legacy.api.server-stubs"]),
      ("svelte/legacy", "createBubbler", ["legacy.api.server-stubs"]),
      ("svelte/legacy", "preventDefault", ["legacy.api.server-stubs"]),
      ("svelte/legacy", "stopPropagation", ["legacy.api.server-stubs"]),
      ("svelte/legacy", "stopImmediatePropagation", ["legacy.api.server-stubs"]),
      ("svelte/legacy", "self", ["legacy.api.server-stubs"]),
      ("svelte/legacy", "trusted", ["legacy.api.server-stubs"]),
      ("svelte/legacy", "once", ["legacy.api.server-stubs"]),
      ("svelte/legacy", "passive", ["legacy.api.server-stubs"]),
      ("svelte/legacy", "nonpassive", ["legacy.api.server-stubs"])]

/-- The exports of the table of sec-conformance-runtime-exports, with their modules. -/
def tableExports : List (String × String) := table.flatMap fun r => r.names.map (r.spec, ·)

/-- On each side every export of the table is either in `specified` or in `pending`, and in one of them
    once: what is left of conformance.runtime.exports for the table is `pending`. -/
theorem accounted (s : Side) :
    (specified s ++ (pending s).map fun e => (e.1, e.2.1)).Perm tableExports ∧ tableExports.Nodup := by
  cases s <;> decide

/-- Nothing is claimed for an export of `pending`. -/
theorem pending_open (s : Side) : ∀ e ∈ pending s, e.2.2 ≠ [] ∧ ¬ Behaves s e.1 e.2.1 := by
  cases s <;> simp [pending, Behaves]

end SvelteElements.Pkg00Front10
