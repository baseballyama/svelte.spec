/-
  Annex D.6 (SvelteRender): axiom audit of the integrated models of bindings and events
  (`SvelteRender/BindEventsIntMedia.lean`, `SvelteRender/BindEventsIntReplay.lean`,
  `SvelteRender/BindEventsIntDispatch.lean`, `SvelteRender/BindEventsIntScroll.lean`,
  `SvelteRender/BindEventsIntMachine.lean`, `SvelteRender/BindEventsIntFocus.lean`,
  `SvelteRender/BindEventsIntCommand.lean`). Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx` (sec-annex-d-lean-checking).
-/
import SvelteRender.BindEventsIntMedia
import SvelteRender.BindEventsIntReplay
import SvelteRender.BindEventsIntDispatch
import SvelteRender.BindEventsIntScroll
import SvelteRender.BindEventsIntMachine
import SvelteRender.BindEventsIntCommand
import SvelteRender.BindEventsIntFocus

/-- info: 'SvelteRender.BindEventsInt.ro_queue_listened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.ro_queue_listened

/-- info: 'SvelteRender.BindEventsInt.ro_quiescent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.ro_quiescent

/-- info: 'SvelteRender.BindEventsInt.q_assigns_only_listened' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.q_assigns_only_listened

/-- info: 'SvelteRender.BindEventsInt.nEffect_agree' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.nEffect_agree

/-- info: 'SvelteRender.BindEventsInt.nEffect_queued' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.nEffect_queued

/-- info: 'SvelteRender.BindEventsInt.nAssign_agree' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.nAssign_agree

/-- info: 'SvelteRender.BindEventsInt.nAssign_ofNum_agree' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.nAssign_ofNum_agree

/-- info: 'SvelteRender.BindEventsInt.nAssign_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.nAssign_inv

/-- info: 'SvelteRender.BindEventsInt.num_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.num_inv

/-- info: 'SvelteRender.BindEventsInt.num_quiescent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.num_quiescent

/-- info: 'SvelteRender.BindEventsInt.num_dispatch_no_write' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.num_dispatch_no_write

/-- info: 'SvelteRender.BindEventsInt.num_dispatch_reads_now' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.num_dispatch_reads_now

/-- info: 'SvelteRender.BindEventsInt.nAssign_ofNum_bound' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.nAssign_ofNum_bound

/-- info: 'SvelteRender.BindEventsInt.dispatch_holds' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.dispatch_holds

/-- info: 'SvelteRender.BindEventsInt.num_no_lost_assignment' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.num_no_lost_assignment

/-- info: 'SvelteRender.BindEventsInt.rate_setup_number' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.rate_setup_number

/-- info: 'SvelteRender.BindEventsInt.volume_setup_nullish' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.volume_setup_nullish

/-- info: 'SvelteRender.BindEventsInt.before_hydration'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.before_hydration'

/-- info: 'SvelteRender.BindEventsInt.before_hydration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.before_hydration

/-- info: 'SvelteRender.BindEventsInt.after_hydration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.after_hydration

/-- info: 'SvelteRender.BindEventsInt.replay_most_recent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.replay_most_recent

/-- info: 'SvelteRender.BindEventsInt.replays_sublist' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.replays_sublist

/-- info: 'SvelteRender.BindEventsInt.replays_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.replays_last

/-- info: 'SvelteRender.BindEventsInt.replay_disconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.replay_disconnected

/-- info: 'SvelteRender.BindEventsInt.no_attrs_after_hydration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.no_attrs_after_hydration

/-- info: 'SvelteRender.BindEventsInt.listeners_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.listeners_fold

/-- info: 'SvelteRender.BindEventsInt.replay_calls_listeners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.replay_calls_listeners

/-- info: 'SvelteRender.BindEventsInt.Sim.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.Sim.refl

/-- info: 'SvelteRender.BindEventsInt.ext_log' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.ext_log

/-- info: 'SvelteRender.BindEventsInt.Sim.seq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.Sim.seq

/-- info: 'SvelteRender.BindEventsInt.Sim.foldl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.Sim.foldl

/-- info: 'SvelteRender.BindEventsInt.callH_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.callH_sim

/-- info: 'SvelteRender.BindEventsInt.wstep_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.wstep_sim

/-- info: 'SvelteRender.BindEventsInt.walk_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.walk_sim

/-- info: 'SvelteRender.BindEventsInt.Sim.post' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.Sim.post

/-- info: 'SvelteRender.BindEventsInt.Sim.of_log' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.Sim.of_log

/-- info: 'SvelteRender.BindEventsInt.ddelGo_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.ddelGo_sim

/-- info: 'SvelteRender.BindEventsInt.ddel_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.ddel_sim

/-- info: 'SvelteRender.BindEventsInt.managedCall_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.managedCall_sim

/-- info: 'SvelteRender.BindEventsInt.managedCall_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.managedCall_log

/-- info: 'SvelteRender.BindEventsInt.invoke_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.invoke_sim

/-- info: 'SvelteRender.BindEventsInt.invokeNode_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.invokeNode_sim

/-- info: 'SvelteRender.BindEventsInt.foldl_log' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.foldl_log

/-- info: 'SvelteRender.BindEventsInt.domDispatch_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.domDispatch_sim

/-- info: 'SvelteRender.BindEventsInt.upToStop_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.upToStop_none

/-- info: 'SvelteRender.BindEventsInt.upToStop_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.upToStop_first

/-- info: 'SvelteRender.BindEventsInt.stop_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.stop_prefix

/-- info: 'SvelteRender.BindEventsInt.upToStop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.upToStop_spec

/-- info: 'SvelteRender.BindEventsInt.stop_delegs_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.stop_delegs_prefix

/-- info: 'SvelteRender.BindEventsInt.stop_delegs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.stop_delegs_eq

/-- info: 'SvelteRender.BindEventsInt.stop_managed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.stop_managed_boundary

/-- info: 'SvelteRender.BindEventsInt.sInv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.sInv_reach

/-- info: 'SvelteRender.BindEventsInt.scroll_quiet_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.scroll_quiet_write

/-- info: 'SvelteRender.BindEventsInt.scroll_nullish' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.scroll_nullish

/-- info: 'SvelteRender.BindEventsInt.scroll_setup_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.scroll_setup_none

/-- info: 'SvelteRender.BindEventsInt.scroll_listener_no_scroll' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.scroll_listener_no_scroll

/-- info: 'SvelteRender.BindEventsInt.scroll_event_reads_now' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.scroll_event_reads_now

/-- info: 'SvelteRender.BindEventsInt.scroll_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.scroll_bounded

/-- info: 'SvelteRender.BindEventsInt.mreach_reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.mreach_reachable

/-- info: 'SvelteRender.BindEventsInt.bind_input_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.bind_input_schedules

/-- info: 'SvelteRender.BindEventsInt.bind_input_equal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.bind_input_equal

/-- info: 'SvelteRender.BindEventsInt.pre_shape' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.pre_shape

/-- info: 'SvelteRender.BindEventsInt.bind_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.bind_after_flush

/-- info: 'SvelteRender.BindEventsInt.lookup_find' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.lookup_find

/-- info: 'SvelteRender.BindEventsInt.bind_flush_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.bind_flush_shows

/-- info: 'SvelteRender.BindEventsInt.render_bind_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.render_bind_value

/-- info: 'SvelteRender.BindEventsInt.render_bind_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.render_bind_checked

/-- info: 'SvelteRender.BindEventsInt.Cmd.noracle_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.Cmd.noracle_laws

/-- info: 'SvelteRender.BindEventsInt.invoke_stoppedM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.invoke_stoppedM

/-- info: 'SvelteRender.BindEventsInt.invokeNode_cleanM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.invokeNode_cleanM

/-- info: 'SvelteRender.BindEventsInt.domDispatch_cleanM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.domDispatch_cleanM

/-- info: 'SvelteRender.BindEventsInt.delegated_not_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.delegated_not_capture

/-- info: 'SvelteRender.BindEventsInt.stop_managed_skipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.stop_managed_skipped

/-- info: 'SvelteRender.BindEventsInt.qInv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.qInv_step

/-- info: 'SvelteRender.BindEventsInt.qs_queue_listened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.qs_queue_listened

/-- info: 'SvelteRender.BindEventsInt.qs_quiescent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.qs_quiescent

/-- info: 'SvelteRender.BindEventsInt.qStep_dispatch_queue' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.qStep_dispatch_queue

/-- info: 'SvelteRender.BindEventsInt.qDrain_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.qDrain_spec

/-- info: 'SvelteRender.BindEventsInt.focus_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.focus_covers

/-- info: 'SvelteRender.BindEventsInt.fSet_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.fSet_spec

/-- info: 'SvelteRender.BindEventsInt.fBlur_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.fBlur_inv

/-- info: 'SvelteRender.BindEventsInt.fInv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.fInv_reach

/-- info: 'SvelteRender.BindEventsInt.focused_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BindEventsInt.focused_agrees
