/-
  Annex D (SvelteLegacy): axiom audit (sec-annex-d-legacy-theorems). Each `#guard_msgs` fails the
  build if a theorem of the library depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of the
  library is listed here.
-/
import SvelteLegacy.Graph
import SvelteLegacy.OrderProofs
import SvelteLegacy.FlushProofs
import SvelteLegacy.PropagateProofs
import SvelteLegacy.State
import SvelteLegacy.Props
import SvelteLegacy.Events
import SvelteLegacy.Slots
import SvelteLegacy.CommandProofs
import SvelteLegacy.Examples

/-- info: 'SvelteLegacy.Reach.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteLegacy.Reach.trans

/-- info: 'SvelteLegacy.Reach.tail' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteLegacy.Reach.tail

/-- info: 'SvelteLegacy.mem_walkers_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.mem_walkers_zero

/-- info: 'SvelteLegacy.mem_walkers_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.mem_walkers_succ

/-- info: 'SvelteLegacy.hasWalk_of_reach' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteLegacy.hasWalk_of_reach

/-- info: 'SvelteLegacy.walk_of_hasWalk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.walk_of_hasWalk

/-- info: 'SvelteLegacy.reach_of_isWalk_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.reach_of_isWalk_mem

/-- info: 'SvelteLegacy.cycle_of_isWalk_not_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.cycle_of_isWalk_not_nodup

/-- info: 'SvelteLegacy.length_le_of_nodup_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.length_le_of_nodup_subset

/-- info: 'SvelteLegacy.hasCycle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.hasCycle_iff

/-- info: 'SvelteLegacy.mem_pdeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.mem_pdeps

/-- info: 'SvelteLegacy.mem_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.mem_edges

/-- info: 'SvelteLegacy.mem_prereqs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.mem_prereqs

/-- info: 'SvelteLegacy.reach_of_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.reach_of_above

/-- info: 'SvelteLegacy.cycle_of_above_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.cycle_of_above_self

/-- info: 'SvelteLegacy.Above.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteLegacy.Above.trans

/-- info: 'SvelteLegacy.foldlM_option_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.foldlM_option_none

/-- info: 'SvelteLegacy.visit_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.visit_none

/-- info: 'SvelteLegacy.cycle_of_fold_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.cycle_of_fold_none

/-- info: 'SvelteLegacy.snoc_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.snoc_inj

/-- info: 'SvelteLegacy.Good.nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.Good.nodup

/-- info: 'SvelteLegacy.Good.subset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.Good.subset

/-- info: 'SvelteLegacy.Good.closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.Good.closed

/-- info: 'SvelteLegacy.Good.prefix' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.Good.prefix

/-- info: 'SvelteLegacy.Good.last' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.Good.last

/-- info: 'SvelteLegacy.Good.split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.Good.split

/-- info: 'SvelteLegacy.Good.prefix_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.Good.prefix_closed

/-- info: 'SvelteLegacy.visit_fold_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.visit_fold_spec

/-- info: 'SvelteLegacy.visit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.visit_spec

/-- info: 'SvelteLegacy.outer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.outer_spec

/-- info: 'SvelteLegacy.order_ok_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.order_ok_spec

/-- info: 'SvelteLegacy.order_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.order_error_iff

/-- info: 'SvelteLegacy.order_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.order_ok_iff

/-- info: 'SvelteLegacy.order_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.order_good

/-- info: 'SvelteLegacy.order_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.order_perm

/-- info: 'SvelteLegacy.order_topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.order_topological

/-- info: 'SvelteLegacy.order_topological_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.order_topological_above

/-- info: 'SvelteLegacy.order_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.order_source

/-- info: 'SvelteLegacy.write_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.write_ran

/-- info: 'SvelteLegacy.write_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.write_trace

/-- info: 'SvelteLegacy.write_env_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.write_env_ne

/-- info: 'SvelteLegacy.write_dirty_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.write_dirty_mono

/-- info: 'SvelteLegacy.write_dirty_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.write_dirty_new

/-- info: 'SvelteLegacy.writes_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.writes_ran

/-- info: 'SvelteLegacy.writes_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.writes_trace

/-- info: 'SvelteLegacy.writes_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.writes_env

/-- info: 'SvelteLegacy.writes_dirty_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.writes_dirty_mono

/-- info: 'SvelteLegacy.writes_dirty_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.writes_dirty_new

/-- info: 'SvelteLegacy.runEffect_of_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.runEffect_of_ran

/-- info: 'SvelteLegacy.runEffect_of_not_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.runEffect_of_not_ran

/-- info: 'SvelteLegacy.stepR_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.stepR_once

/-- info: 'SvelteLegacy.fold_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.fold_once

/-- info: 'SvelteLegacy.flush_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.flush_once

/-- info: 'SvelteLegacy.fold_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.fold_idle

/-- info: 'SvelteLegacy.flush_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.flush_idle

/-- info: 'SvelteLegacy.pass1_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.pass1_step

/-- info: 'SvelteLegacy.pass1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.pass1_spec

/-- info: 'SvelteLegacy.pass2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.pass2_spec

/-- info: 'SvelteLegacy.flush_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.flush_spec

/-- info: 'SvelteLegacy.flush_in_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.flush_in_order

/-- info: 'SvelteLegacy.flush_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.flush_fresh

/-- info: 'SvelteLegacy.flush_runs_dirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.flush_runs_dirty

/-- info: 'SvelteLegacy.flush_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.flush_clean

/-- info: 'SvelteLegacy.initial_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.initial_run

/-- info: 'SvelteLegacy.external_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.external_pre

/-- info: 'SvelteLegacy.reachable_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.reachable_clean

/-- info: 'SvelteLegacy.reachable_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.reachable_pre

/-- info: 'SvelteLegacy.effWrites_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.effWrites_sub

/-- info: 'SvelteLegacy.writes_dirty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.writes_dirty_iff

/-- info: 'SvelteLegacy.external_dirty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.external_dirty_iff

/-- info: 'SvelteLegacy.runEffect_dirty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.runEffect_dirty_iff

/-- info: 'SvelteLegacy.split_snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.split_snoc

/-- info: 'SvelteLegacy.pass1_step2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.pass1_step2

/-- info: 'SvelteLegacy.pass1_spec2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.pass1_spec2

/-- info: 'SvelteLegacy.flush_spec2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.flush_spec2

/-- info: 'SvelteLegacy.flush_propagates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.flush_propagates

/-- info: 'SvelteLegacy.flush_runs_only_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.flush_runs_only_if

/-- info: 'SvelteLegacy.handler_flush_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.handler_flush_runs

/-- info: 'SvelteLegacy.assign_same_primitive' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.assign_same_primitive

/-- info: 'SvelteLegacy.assign_nan' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.assign_nan

/-- info: 'SvelteLegacy.assign_object' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.assign_object

/-- info: 'SvelteLegacy.mutate_invalidates_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.mutate_invalidates_iff

/-- info: 'SvelteLegacy.immutable_same_object' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.immutable_same_object

/-- info: 'SvelteLegacy.write_of_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.write_of_equal

/-- info: 'SvelteLegacy.prop_default' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.prop_default

/-- info: 'SvelteLegacy.prop_default_lazy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.prop_default_lazy

/-- info: 'SvelteLegacy.prop_bind_default' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.prop_bind_default

/-- info: 'SvelteLegacy.propReads_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.propReads_append

/-- info: 'SvelteLegacy.propReads_undef_cell' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.propReads_undef_cell

/-- info: 'SvelteLegacy.prop_default_not_restored' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.prop_default_not_restored

/-- info: 'SvelteLegacy.viewKeys_sublist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.viewKeys_sublist

/-- info: 'SvelteLegacy.viewKeys_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.viewKeys_excluded

/-- info: 'SvelteLegacy.view_write_then_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.view_write_then_parent

/-- info: 'SvelteLegacy.view_delete_permanent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.view_delete_permanent

/-- info: 'SvelteLegacy.handlerRuns_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.handlerRuns_congr

/-- info: 'SvelteLegacy.once_at_most' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.once_at_most

/-- info: 'SvelteLegacy.self_rejects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.self_rejects

/-- info: 'SvelteLegacy.once_consumed_by_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.once_consumed_by_rejected

/-- info: 'SvelteLegacy.innerHandler_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.innerHandler_shape

/-- info: 'SvelteLegacy.listenersOf_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.listenersOf_add

/-- info: 'SvelteLegacy.listenersOf_add_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.listenersOf_add_other

/-- info: 'SvelteLegacy.remove_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.remove_add

/-- info: 'SvelteLegacy.foldl_cancel' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.foldl_cancel

/-- info: 'SvelteLegacy.dispatch_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.dispatch_spec

/-- info: 'SvelteLegacy.fillOf_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.fillOf_none_iff

/-- info: 'SvelteLegacy.renderSlot_fallback' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.renderSlot_fallback

/-- info: 'SvelteLegacy.dollarSlots_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.dollarSlots_iff

/-- info: 'SvelteLegacy.dollarSlots_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.dollarSlots_children

/-- info: 'SvelteLegacy.tinyFold_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.tinyFold_mem

/-- info: 'SvelteLegacy.tinyBody_targets' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.tinyBody_targets

/-- info: 'SvelteLegacy.mem_progStmts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.mem_progStmts

/-- info: 'SvelteLegacy.tiny_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.tiny_hyp

/-- info: 'SvelteLegacy.Examples.order_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.Examples.order_example

/-! ### SvelteLegacy.Props -/

/-- info: 'SvelteLegacy.propFlushes_undef' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.propFlushes_undef

/-- info: 'SvelteLegacy.prop_default_not_restored_unread' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.prop_default_not_restored_unread

/-- info: 'SvelteLegacy.renderSlot_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.renderSlot_both
