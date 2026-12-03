/-
  Annex D (SvelteLegacy, legacy-full): axiom audit of the models of `svelte:component`,
  `svelte:self`, `beforeUpdate` and `afterUpdate`, the Svelte 4 component API and `svelte/legacy`
  (sec-annex-d-legacy-full-theorems). Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for
  example `sorryAx`. Every theorem of `LegacyFullLifecycle`, `LegacyFullTree`,
  `LegacyFullDynamic`, `LegacyFullApi` and `LegacyFullProps` is listed here.
-/
import SvelteLegacy.LegacyFullTree
import SvelteLegacy.LegacyFullDynamic
import SvelteLegacy.LegacyFullApi
import SvelteLegacy.LegacyFullProps

/-- info: 'SvelteLegacy.LegacyFull.effSigs_cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.effSigs_cons

/-- info: 'SvelteLegacy.LegacyFull.write1_trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.write1_trace

/-- info: 'SvelteLegacy.LegacyFull.write1_deps' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.write1_deps

/-- info: 'SvelteLegacy.LegacyFull.write1_stale_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.write1_stale_mono

/-- info: 'SvelteLegacy.LegacyFull.write1_next_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.write1_next_mono

/-- info: 'SvelteLegacy.LegacyFull.write1_stale_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.write1_stale_self

/-- info: 'SvelteLegacy.LegacyFull.write1_next_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.write1_next_self

/-- info: 'SvelteLegacy.LegacyFull.writes_trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.writes_trace

/-- info: 'SvelteLegacy.LegacyFull.writes_deps' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.writes_deps

/-- info: 'SvelteLegacy.LegacyFull.writes_stale_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.writes_stale_mono

/-- info: 'SvelteLegacy.LegacyFull.writes_next_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.writes_next_mono

/-- info: 'SvelteLegacy.LegacyFull.writes_stale_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.writes_stale_self

/-- info: 'SvelteLegacy.LegacyFull.writes_next_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.writes_next_self

/-- info: 'SvelteLegacy.LegacyFull.runEff_trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.runEff_trace

/-- info: 'SvelteLegacy.LegacyFull.runEff_deps_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.runEff_deps_self

/-- info: 'SvelteLegacy.LegacyFull.runEff_deps_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.runEff_deps_other

/-- info: 'SvelteLegacy.LegacyFull.runEff_stale_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.runEff_stale_other

/-- info: 'SvelteLegacy.LegacyFull.runEff_next_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.runEff_next_other

/-- info: 'SvelteLegacy.LegacyFull.runEff_self_clean' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.runEff_self_clean

/-- info: 'SvelteLegacy.LegacyFull.foldl_trace_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.foldl_trace_sub

/-- info: 'SvelteLegacy.LegacyFull.foldl_trace_prefix' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.foldl_trace_prefix

/-- info: 'SvelteLegacy.LegacyFull.foldl_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.foldl_runs

/-- info: 'SvelteLegacy.LegacyFull.travStep_trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.travStep_trace

/-- info: 'SvelteLegacy.LegacyFull.userStep_trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.userStep_trace

/-- info: 'SvelteLegacy.LegacyFull.createStep_trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.createStep_trace

/-- info: 'SvelteLegacy.LegacyFull.step_prefix_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.step_prefix_of

/-- info: 'SvelteLegacy.LegacyFull.travStep_stale_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.travStep_stale_other

/-- info: 'SvelteLegacy.LegacyFull.userStep_stale_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.userStep_stale_other

/-- info: 'SvelteLegacy.LegacyFull.createStep_stale_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.createStep_stale_other

/-- info: 'SvelteLegacy.LegacyFull.travStep_stale_user' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.travStep_stale_user

/-- info: 'SvelteLegacy.LegacyFull.createStep_stale_user' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.createStep_stale_user

/-- info: 'SvelteLegacy.LegacyFull.foldl_stale_pres' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.foldl_stale_pres

/-- info: 'SvelteLegacy.LegacyFull.pairwise_lt_of_sublist_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.pairwise_lt_of_sublist_range

/-- info: 'SvelteLegacy.LegacyFull.batch_trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.batch_trace

/-- info: 'SvelteLegacy.LegacyFull.batch_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.batch_once

/-- info: 'SvelteLegacy.LegacyFull.batch_runs_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.batch_runs_stale

/-- info: 'SvelteLegacy.LegacyFull.write1_next_of_change' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.write1_next_of_change

/-- info: 'SvelteLegacy.LegacyFull.writes_next_of_change' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.writes_next_of_change

/-- info: 'SvelteLegacy.LegacyFull.userRun_marks_next' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.userRun_marks_next

/-- info: 'SvelteLegacy.LegacyFull.userStep_next_nonuser' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.userStep_next_nonuser

/-- info: 'SvelteLegacy.LegacyFull.userStep_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.userStep_run

/-- info: 'SvelteLegacy.LegacyFull.user_write_reruns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.user_write_reruns

/-- info: 'SvelteLegacy.LegacyFull.runEff_keeps_dep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.runEff_keeps_dep

/-- info: 'SvelteLegacy.LegacyFull.steps_keep_dep' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.steps_keep_dep

/-- info: 'SvelteLegacy.LegacyFull.after_update_write_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.after_update_write_reruns

/-- info: 'SvelteLegacy.LegacyFull.write1_stale_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.write1_stale_iff

/-- info: 'SvelteLegacy.LegacyFull.external_stale_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.external_stale_iff

/-- info: 'SvelteLegacy.LegacyFull.createSteps_trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.createSteps_trace

/-- info: 'SvelteLegacy.LegacyFull.creation_trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.creation_trace

/-- info: 'SvelteLegacy.LegacyFull.userSteps_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.userSteps_all

/-- info: 'SvelteLegacy.LegacyFull.init_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.init_trace

/-- info: 'SvelteLegacy.LegacyFull.runEff_records' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.runEff_records

/-- info: 'SvelteLegacy.LegacyFull.write1_unrecorded' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.write1_unrecorded

/-- info: 'SvelteLegacy.LegacyFull.filter_opt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.filter_opt

/-- info: 'SvelteLegacy.LegacyFull.flatC_nonusers' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.flatC_nonusers

/-- info: 'SvelteLegacy.LegacyFull.flatL_nonusers' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.flatL_nonusers

/-- info: 'SvelteLegacy.LegacyFull.flatC_users' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.flatC_users

/-- info: 'SvelteLegacy.LegacyFull.flatL_users' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.flatL_users

/-- info: 'SvelteLegacy.LegacyFull.filterMap_range_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.filterMap_range_filter

/-- info: 'SvelteLegacy.LegacyFull.userAt_effsOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.userAt_effsOf

/-- info: 'SvelteLegacy.LegacyFull.labels_nonusers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.labels_nonusers

/-- info: 'SvelteLegacy.LegacyFull.labels_users' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.labels_users

/-- info: 'SvelteLegacy.LegacyFull.tree_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.tree_init

/-- info: 'SvelteLegacy.LegacyFull.tree_batch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.tree_batch

/-- info: 'SvelteLegacy.LegacyFull.nesting_child' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.nesting_child

/-- info: 'SvelteLegacy.LegacyFull.nesting_parent_child' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.nesting_parent_child

/-- info: 'SvelteLegacy.LegacyFull.createdIds_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.createdIds_append

/-- info: 'SvelteLegacy.LegacyFull.destroyedIds_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.destroyedIds_append

/-- info: 'SvelteLegacy.LegacyFull.dyn_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.dyn_same

/-- info: 'SvelteLegacy.LegacyFull.dyn_switch' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.dyn_switch

/-- info: 'SvelteLegacy.LegacyFull.dyn_falsy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.dyn_falsy

/-- info: 'SvelteLegacy.LegacyFull.dynInit_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.dynInit_inv

/-- info: 'SvelteLegacy.LegacyFull.dynStep_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.dynStep_inv

/-- info: 'SvelteLegacy.LegacyFull.dyn_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.dyn_invariant

/-- info: 'SvelteLegacy.LegacyFull.dyn_server_init' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.dyn_server_init

/-- info: 'SvelteLegacy.LegacyFull.static_ignores' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.static_ignores

/-- info: 'SvelteLegacy.LegacyFull.self_unfold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.self_unfold

/-- info: 'SvelteLegacy.LegacyFull.each_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.each_empty

/-- info: 'SvelteLegacy.LegacyFull.placementOk_trueN' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.placementOk_trueN

/-- info: 'SvelteLegacy.LegacyFull.placementOk_trueL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.placementOk_trueL

/-- info: 'SvelteLegacy.LegacyFull.placement_unguardedN' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.placement_unguardedN

/-- info: 'SvelteLegacy.LegacyFull.placement_unguardedL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.placement_unguardedL

/-- info: 'SvelteLegacy.LegacyFull.unguarded_noneN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.unguarded_noneN

/-- info: 'SvelteLegacy.LegacyFull.unguarded_noneL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.unguarded_noneL

/-- info: 'SvelteLegacy.LegacyFull.unguarded_diverges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.unguarded_diverges

/-- info: 'SvelteLegacy.LegacyFull.guarded_someN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.guarded_someN

/-- info: 'SvelteLegacy.LegacyFull.guarded_someL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.guarded_someL

/-- info: 'SvelteLegacy.LegacyFull.guarded_terminates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.guarded_terminates

/-- info: 'SvelteLegacy.LegacyFull.set_then_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.set_then_flush

/-- info: 'SvelteLegacy.LegacyFull.accessor_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.accessor_sync

/-- info: 'SvelteLegacy.LegacyFull.no_accessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.no_accessor

/-- info: 'SvelteLegacy.LegacyFull.apiFlush_destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.apiFlush_destroyed

/-- info: 'SvelteLegacy.LegacyFull.apiAssign_destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.apiAssign_destroyed

/-- info: 'SvelteLegacy.LegacyFull.mountSet_destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.mountSet_destroyed

/-- info: 'SvelteLegacy.LegacyFull.applyCall_destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.applyCall_destroyed

/-- info: 'SvelteLegacy.LegacyFull.destroy_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.destroy_final

/-- info: 'SvelteLegacy.LegacyFull.mountSet_ignores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.mountSet_ignores

/-- info: 'SvelteLegacy.LegacyFull.mountSet_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.mountSet_sync

/-- info: 'SvelteLegacy.LegacyFull.mountSet_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.mountSet_export

/-- info: 'SvelteLegacy.LegacyFull.mountSet_export_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.mountSet_export_dom

/-- info: 'SvelteLegacy.LegacyFull.on_then_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.on_then_remove

/-- info: 'SvelteLegacy.LegacyFull.single_modifier' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.single_modifier

/-- info: 'SvelteLegacy.LegacyFull.canonical_inner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.canonical_inner

/-- info: 'SvelteLegacy.LegacyFull.filter_ite_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.filter_ite_ne

/-- info: 'SvelteLegacy.LegacyFull.directive_as_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.directive_as_chain

/-- info: 'SvelteLegacy.LegacyFull.handlers_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.handlers_all

/-- info: 'SvelteLegacy.LegacyFull.handlers_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.handlers_stop

/-- info: 'SvelteLegacy.LegacyFull.bubble_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.bubble_spec

/-- info: 'SvelteLegacy.LegacyFull.bubble_on_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.bubble_on_remove

/-- info: 'SvelteLegacy.LegacyFull.bubble_on_remove_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.bubble_on_remove_fresh

/-- info: 'SvelteLegacy.LegacyFull.immutable_props' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.immutable_props

/-- info: 'SvelteLegacy.LegacyFull.mutable_props' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.mutable_props

/-- info: 'SvelteLegacy.LegacyFull.jsSet_changes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.jsSet_changes_iff

/-- info: 'SvelteLegacy.LegacyFull.jsSet_object_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.jsSet_object_changes

/-- info: 'SvelteLegacy.LegacyFull.mutable_props_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.mutable_props_run

/-- info: 'SvelteLegacy.LegacyFull.immutable_props_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.immutable_props_run

/-- info: 'SvelteLegacy.LegacyFull.immutable_mutation_no_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.immutable_mutation_no_run

/-- info: 'SvelteLegacy.LegacyFull.immutable_new_object_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.immutable_new_object_runs

/-- info: 'SvelteLegacy.LegacyFull.jsSet_objects' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteLegacy.LegacyFull.jsSet_objects
