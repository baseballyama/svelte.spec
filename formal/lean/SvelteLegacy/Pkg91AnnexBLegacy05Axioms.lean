/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-05): the axiom audit of the theorems of
  SvelteLegacy/Pkg91AnnexBLegacy05*.lean. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem
  of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteLegacy.Pkg91AnnexBLegacy05Examples

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Follows.head' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Follows.head

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.missing_mono'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.missing_mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.missing_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.missing_lt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.fold_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.fold_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.addB_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.addB_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.mem_addAll_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.mem_addAll_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.mem_dedup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.mem_dedup

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.implicit_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.implicit_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.mem_eachCollectionBindings_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.mem_eachCollectionBindings_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.follows_declared'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.follows_declared

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.mem_itemBindings_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.mem_itemBindings_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.isObj_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.isObj_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.O_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.O_self

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.jsSet_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.jsSet_self

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.jsSet_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.jsSet_mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.itemChanged_obj'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.itemChanged_obj

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.invalidate_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.invalidate_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.invalidateB_fold'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.invalidateB_fold

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.lookup_setProp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.lookup_setProp

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.get_put'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.get_put

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.placeOf_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.placeOf_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.execOp_item'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.execOp_item

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.execOp_mono'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.execOp_mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.ops_mono'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.ops_mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.execOp_dirty'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.execOp_dirty

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.ops_dirty'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.ops_dirty

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.runEffect_mono'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.runEffect_mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.pass_mono'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.pass_mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.flush_mono'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.flush_mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.stepR_trace'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.stepR_trace

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.pass_trace'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.pass_trace

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.pass_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.pass_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.flush_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.flush_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.steps_only'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.steps_only

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.flush_only'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.flush_only

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.execOp_cinv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.execOp_cinv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.ops_cinv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.ops_cinv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.execOp_item_cinv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.execOp_item_cinv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.bump_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.bump_length

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.controls_pos'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.controls_pos

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.ipathAt_suffix'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.ipathAt_suffix

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.mount_leaves'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.mount_leaves

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.goodFrames_cons'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.goodFrames_cons

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.update_leaves'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.update_leaves

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.dependsOn_hit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.dependsOn_hit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.update_fresh'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.update_fresh

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.dependsOnItem_hit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.dependsOnItem_hit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.update_fresh_item'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.update_fresh_item

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.scopeOf_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.scopeOf_cons

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.controls_site'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.controls_site

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.controls_block'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.controls_block

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.findFrame_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.findFrame_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.reactive_of_eachState'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.reactive_of_eachState

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.reactive_known'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.reactive_known

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.item_target_reactive'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.item_target_reactive

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.rstmt_dep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.rstmt_dep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.rstmt_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.rstmt_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.reach_ran'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.reach_ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.item_event_updates'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.item_event_updates

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.resolve_ctx'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.resolve_ctx

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.ctx_direct'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.ctx_direct

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.item_event_context'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.item_event_context

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.body_assigned'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.body_assigned

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.reach_dirty'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.reach_dirty

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.item_event_only'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.item_event_only

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.each_item_writes'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.each_item_writes

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.each_item_writes_element'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.each_item_writes_element

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.each_item_assign'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.each_item_assign

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.each_item_assign_context'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.each_item_assign_context

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.ItemEvent.reactive'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.ItemEvent.reactive

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.variable_direct'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.variable_direct

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.each_item_mutate'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.each_item_mutate

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.each_item_transitive'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.each_item_transitive

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.follows_dep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.follows_dep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.each_item_let_not_followed'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.each_item_let_not_followed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.each_item_enclosing'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.each_item_enclosing

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.each_item_enclosing_context'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.each_item_enclosing_context

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.each_item_let_event'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.each_item_let_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.each_item_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.each_item_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.class_state'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.class_state

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.same_reads'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.same_reads

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.class_instantiates'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.class_instantiates

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.class_excluded_instantiates'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.class_excluded_instantiates

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.class_mount_shows'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.class_mount_shows

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.class_as_state_throws'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.class_as_state_throws

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.compiles_of'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.compiles_of

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.nested_event'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.nested_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.nested_updates'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.nested_updates

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.flat_event'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.flat_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.flat_transitive'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.flat_transitive

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.flat_mutate'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.flat_mutate

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.flat_not_followed'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.flat_not_followed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.prim_event'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.prim_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.prim_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.prim_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.prim_writes'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.prim_writes

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.cls_hyp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.cls_hyp

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.cls_example'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.cls_example

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.constant_event'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.constant_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.constant_context'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.constant_context

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.constant_shows'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.constant_shows

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.flat_let_event'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.flat_let_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy05.Examples.keyed_shows'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy05.Examples.keyed_shows
