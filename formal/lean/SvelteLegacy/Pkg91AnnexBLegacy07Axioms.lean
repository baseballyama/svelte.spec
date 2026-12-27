/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-07): the axiom audit of the theorems of
  SvelteLegacy/Pkg91AnnexBLegacy07*.lean. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem
  of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteLegacy.Pkg91AnnexBLegacy07Examples
import SvelteLegacy.Pkg91AnnexBLegacy07Handlers

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.isUndefined_iff'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.isUndefined_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.isUndefined_false_iff'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.isUndefined_false_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.isObj_iff'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.isObj_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.safeEquals_iff'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.safeEquals_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.strictEquals_iff'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.strictEquals_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.legacyEquals_eq'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.legacyEquals_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.jsSet_val'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.jsSet_val

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.jsSet_le'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.jsSet_le

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.jsSet_ver_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.jsSet_ver_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.jsSet_keeps_or'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.jsSet_keeps_or

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.not_equal_of_ne'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.not_equal_of_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.not_equal_of_obj'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.not_equal_of_obj

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.propGet_fst'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.propGet_fst

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.propGet_snd'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.propGet_snd

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.Same.rfl'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.Same.rfl'

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.Same.trans'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.Same.trans'

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.Same.ver'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.Same.ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.Same.vals'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.Same.vals

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.Same.stale'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.Same.stale

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.Same.runOf'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.Same.runOf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.visit_spec'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.visit_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.visits_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.visits_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.phases_disjoint'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.phases_disjoint

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.flush_core'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.flush_core

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.flush_log'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.flush_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.flush_heap'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.flush_heap

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.flush_srcs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.flush_srcs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.flush_passedVal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.flush_passedVal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.flush_cells'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.flush_cells

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.flush_val'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.flush_val

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.flush_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.flush_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.cellStale_false_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.cellStale_false_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.cellStale_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.cellStale_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.fresh_seen'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.fresh_seen

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.runOf_isSome'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.runOf_isSome

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.flush_quiet'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.flush_quiet

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.mem_flushRuns'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.mem_flushRuns

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.propVal_flush'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.propVal_flush

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.vals_flush'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.vals_flush

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.runs_iff_stale'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.runs_iff_stale

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.not_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.not_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.runs_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.runs_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.After.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.After.refl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.After.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.After.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.After.ver_le'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.After.ver_le

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.freshCell_after'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.freshCell_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.settle_after'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.settle_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.refresh_after'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.refresh_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.flush_after'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.flush_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.writeSrc_after'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.writeSrc_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.setter_after'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.setter_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.override_after'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.override_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.heap_after' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.heap_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.step_after'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.step_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.steps_after'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.steps_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.steps_append'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.steps_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.writeSrc_last'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.writeSrc_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.setter_last'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.setter_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.assignProp_last'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.assignProp_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.mutateProp_last'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.mutateProp_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.step_last'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.step_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.steps_last'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.steps_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.exec_quiet'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.exec_quiet

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.received_eq'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.received_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.sig_of_readsProp'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.sig_of_readsProp

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.sig_of_readsSrc'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.sig_of_readsSrc

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.parent_sigs'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.parent_sigs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.fresh_cell'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.fresh_cell

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.fresh_val'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.fresh_val

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.prop_ver_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.prop_ver_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.raw_ver_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.raw_ver_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.direct_false_of_unbound'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.direct_false_of_unbound

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.direct_false_of_step6'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.direct_false_of_step6

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.srcs_ver_flush'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.srcs_ver_flush

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.write_reevaluates'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.write_reevaluates

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.propVal_reevaluated'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.propVal_reevaluated

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.reader_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.reader_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.prop_update'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.prop_update

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.prop_update_ops'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.prop_update_ops

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.child_runs_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.child_runs_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.equal_not_evaluated'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.equal_not_evaluated

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.object_change'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.object_change

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.mutation_invalidates'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.mutation_invalidates

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.parent_mutation'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.parent_mutation

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.immutable_runs_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.immutable_runs_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.immutable_mutation'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.immutable_mutation

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.mutable_runs_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.mutable_runs_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.fresh_refresh'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.fresh_refresh

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.override_stale'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.override_stale

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.override_val'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.override_val

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.parent_not_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.parent_not_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.local_assignment'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.local_assignment

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.local_value_lasts'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.local_value_lasts

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.parent_replaces'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.parent_replaces

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.setter_writes'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.setter_writes

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.bound_assignment'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.bound_assignment

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.mutate_unfold'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.mutate_unfold

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.quiet_refresh'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.quiet_refresh

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.bound_mutation_source'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.bound_mutation_source

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.bound_mutation'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.bound_mutation

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.unbound_mutation'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.unbound_mutation

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.runes_child_mutation'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.runes_child_mutation

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.flushRuns_no_fallback'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.flushRuns_no_fallback

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.flush_evaluations'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.flush_evaluations

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.step_evaluations'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.step_evaluations

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.steps_evaluations'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.steps_evaluations

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.create_evaluations'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.create_evaluations

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.creates_evaluations'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.creates_evaluations

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.setters_last'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.setters_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.initProp_log'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.initProp_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.initProp_evaluations'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.initProp_evaluations

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.initState_succ'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.initState_succ

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.initState_evaluations'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.initState_evaluations

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.default_lazy'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.default_lazy

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.fresh_fb'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.fresh_fb

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.refresh_fb'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.refresh_fb

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.override_fb'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.override_fb

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.step_fallback'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.step_fallback

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.steps_fallback'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.steps_fallback

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.default_not_restored'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.default_not_restored

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.default_not_restored_flush'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.default_not_restored_flush

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.initProp_unbound'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.initProp_unbound

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.default_kept'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.default_kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.initProp_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.initProp_bound

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.initProp_after_srcs'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.initProp_after_srcs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.initState_mono'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.initState_mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.creates_data'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.creates_data

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.before_last'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.before_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.mount_bind_default'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.mount_bind_default

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.Syn.eval_congr'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.Syn.eval_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.lookup_table'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.lookup_table

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.store_eq'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.store_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.runSegs_state'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.runSegs_state

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.bound_mutation_fresh'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.bound_mutation_fresh

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.writes_last'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.writes_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.writes_after'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.writes_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.writes_reevaluate'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.writes_reevaluate

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.prop_update_writes'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.prop_update_writes

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.child_runs_iff_writes'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.child_runs_iff_writes

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.callbacks_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.callbacks_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.refresh_idem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.refresh_idem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.mutate_refresh'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.mutate_refresh

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.holder_obj'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.holder_obj

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.bound_mutation_any'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.bound_mutation_any

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.parent_reader_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.parent_reader_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.pending_fresh'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.pending_fresh

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.pending_refresh'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.pending_refresh

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.pending_of'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.pending_of

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.pending_step'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.pending_step

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.pending_steps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.pending_steps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.bound_mutation_in_handler'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.bound_mutation_in_handler

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.runes_child_mutation_in_handler'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.runes_child_mutation_in_handler

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.unbound_mutation_srcs'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.unbound_mutation_srcs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.unbound_mutation_in_handler'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.unbound_mutation_in_handler

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.creates_fallback'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.creates_fallback

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.default_not_restored_init'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.default_not_restored_init

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.bound_default_not_restored'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.bound_default_not_restored

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.jsSet_same_obj'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.jsSet_same_obj

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.immutable_child_mutation'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.immutable_child_mutation

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.immutable_parent_mutation'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.immutable_parent_mutation

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.bound_mutation_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.bound_mutation_direct

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy07.own_write_callbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy07.own_write_callbacks
