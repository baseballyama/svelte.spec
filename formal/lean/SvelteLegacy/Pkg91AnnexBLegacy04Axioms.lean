/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-04): the axiom audit of the theorems of
  SvelteLegacy/Pkg91AnnexBLegacy04*.lean. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem
  of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteLegacy.Pkg91AnnexBLegacy04Examples

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Later.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Later.refl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Later.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Later.le

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Later.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Later.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Later.eq_of_version' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Later.eq_of_version

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.later_jsSet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.later_jsSet

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Core.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Core.le

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Core.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Core.refl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Core.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Core.mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Core.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Core.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Core.of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Core.of_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.core_note' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.core_note

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.store_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.store_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.core_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.core_store

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.store_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.store_frame

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.invalidateB_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.invalidateB_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.invalidates_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.invalidates_fold

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.invalidate_fold_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.invalidate_fold_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.lookup_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.objChanges_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.objChanges_only

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.core_setObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.core_setObj

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Steps.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Steps.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Steps.none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Steps.none

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Steps.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Steps.same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.steps_mutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.steps_mutation

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.steps_execOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.steps_execOp

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.steps_foldOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.steps_foldOps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.steps_callProc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.steps_callProc

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.steps_fire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.steps_fire

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.write_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.write_later

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.write_later'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.write_later'

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.stepR_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.stepR_later

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.fold_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.fold_later

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.flush_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.flush_later

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.flush_clean'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.flush_clean'

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.reach_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.reach_clean

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.inst_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.inst_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.updated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.updated_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.mutated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.mutated_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.mutated_updated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.mutated_updated

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.inTemplate_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.inTemplate_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.ctxUpdated_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.ctxUpdated_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.isLegacyState_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.isLegacyState_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.implicit_undeclared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.implicit_undeclared

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.isLegacyState_not_implicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.isLegacyState_not_implicit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.mem_eachCollectionBindings_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.mem_eachCollectionBindings_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.const_isLegacyState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.const_isLegacyState

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.module_not_reactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.module_not_reactive

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.not_reactive_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.not_reactive_of

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.reactive_isDependency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.reactive_isDependency

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.mem_legacyTemplateDeps_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.mem_legacyTemplateDeps_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.mem_indirect_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.mem_indirect_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.indirect_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.indirect_none

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.findFrame_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.findFrame_none

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.findFrame_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.findFrame_some

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.placeOf_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.placeOf_obj

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.top_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.top_obj

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.afterMutation_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.afterMutation_targets

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.good_execOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.good_execOp

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.invalidates_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.invalidates_loc

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.afterMutation_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.afterMutation_loc

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.execOp_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.execOp_loc

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.good_callProc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.good_callProc

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.controls_sites' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.controls_sites

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.foldOps_loc_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.foldOps_loc_none

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.good_fire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.good_fire

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.fired_mutated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.fired_mutated

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.leafAt_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.leafAt_mount

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.leafAt_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.leafAt_update

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.itemsChg_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.itemsChg_self

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.updateT_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.updateT_idle

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.step_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.step_at

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.last_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.last_eval

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.invalidated_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.invalidated_changed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.rd_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.rd_inst

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.always_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.always_reads

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.reads_dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.reads_dep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.updated_of_invalidated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.updated_of_invalidated

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.mutation_invalidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.mutation_invalidates

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.mutation_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.mutation_updates

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.no_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.no_update

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.log_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.log_nil

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.classification

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.classification_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.classification_plain

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.module_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.module_script

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.const_mutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.const_mutation

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.import_mutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.import_mutation

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.method_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.method_call

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.invalidated_by_assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.invalidated_by_assignment

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.method_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.method_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.select_indirect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.select_indirect

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.select_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.select_only

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.hasCall_coarse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.hasCall_coarse

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.expression_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.expression_update

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.coarse_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.coarse_update

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.deepReads_not_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.deepReads_not_src

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.bindSignals_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.bindSignals_src

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.coarse_inner_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.coarse_inner_state

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.this_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.this_update

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.unmarked_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.unmarked_update

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.coarse_collection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.coarse_collection

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.unmarked_update_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.unmarked_update_any

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.eval_call_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.eval_call_reads

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.walk_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.walk_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.evalE_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.evalE_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.callFn_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.callFn_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.eval_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.eval_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.evalE_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.evalE_values

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.callFn_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.callFn_values

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.eval_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.eval_plain

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.okT_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.okT_mount

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.mount_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.mount_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.mutated_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.mutated_class

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.class_without_source_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.class_without_source_throws

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Examples.all_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Examples.all_targets

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Examples.first_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Examples.first_target

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Examples.leaf_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Examples.leaf_exists

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Examples.unique_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Examples.unique_nil

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Examples.changed_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Examples.changed_only

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.pass1_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.pass1_ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.reach_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.reach_settled

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.no_assignment_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.no_assignment_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy04.Examples.two_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy04.Examples.two_unique
