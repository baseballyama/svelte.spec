/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-06): the axiom audit of the theorems of
  SvelteLegacy/Pkg91AnnexBLegacy06*.lean. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem
  of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteLegacy.Pkg91AnnexBLegacy06Examples

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.refsIn_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.refsIn_false

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.refsIn_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.refsIn_true

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.refsT_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.refsT_false

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.refsT_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.refsT_true

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.refsC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.refsC

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.refsS'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.refsS

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.mem_dedup''
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.mem_dedup'

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.mem_deps_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.mem_deps_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.called_function_reads'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.called_function_reads

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.assign_target_reads'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.assign_target_reads

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.FirstBefore.filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.FirstBefore.filter

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.FirstBefore.dedup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.FirstBefore.dedup

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.deps_order'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.deps_order

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.Guarded.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.Guarded.append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.Guarded.snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.Guarded.snoc

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.foldlM_append_some'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.foldlM_append_some

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.visits_append'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.visits_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.visits_guarded'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.visits_guarded

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.visit_guarded'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.visit_guarded

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.dependency_order'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.dependency_order

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.component_dependency_order'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.component_dependency_order

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.mem_assigned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.mem_assigned

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.mem_lhs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.mem_lhs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.mem_bodies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.mem_bodies

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.mem_implicit_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.mem_implicit_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.implicit_not_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.implicit_not_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.implicit_source'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.implicit_source

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.implicit_dependency'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.implicit_dependency

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.same_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.same_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.same_obj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.same_obj

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.setSrc_env'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.setSrc_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.check_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.check_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.check_untracked' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.check_untracked

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.write_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.write_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.setSrc_logs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.setSrc_logs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.put_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.put_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.putAll_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.putAll_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.put_pres'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.put_pres

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.putAll_pres'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.putAll_pres

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.iter_pres' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.iter_pres

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.exec_pres'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.exec_pres

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.callProc_pres'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.callProc_pres

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.ofCall_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.ofCall_quiet

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.iter_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.iter_quiet

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.exec_quiet'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.exec_quiet

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.noop_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.noop_quiet

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.callProc_quiet'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.callProc_quiet

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.execTop_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.execTop_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.execTop_pres'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.execTop_pres

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.iter_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.iter_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.exec_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.exec_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.iter_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.iter_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.exec_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.exec_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.callProc_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.callProc_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.js_exec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.js_exec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.ok_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.ok_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.body_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.body_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.body_as_written'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.body_as_written

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.client_statement'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.client_statement

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.server_statement'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.server_statement

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.breakAt_js'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.breakAt_js

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.break_ends_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.break_ends_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.reactive_assign'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.reactive_assign

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.compound_undefined'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.compound_undefined

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.snoc_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.snoc_split

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.mid_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.mid_split

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.Cause.append'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.Cause.append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.valAt_snoc'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.valAt_snoc

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.inv_event'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.inv_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.inv_emit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.inv_emit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.inv_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.inv_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.inv_set'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.inv_set

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.inv_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.inv_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.syncOK_append'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.syncOK_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.syncOK_set'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.syncOK_set

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.During.append'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.During.append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.setSrc_ran'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.setSrc_ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.setSrc_err'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.setSrc_err

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.setSrc_dirty'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.setSrc_dirty

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.good_set'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.good_set

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.good_emit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.good_emit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.good_execTop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.good_execTop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.execTop_ran'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.execTop_ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.execTop_dirty'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.execTop_dirty

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.during_set'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.during_set

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.stepR_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.stepR_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.fold_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.fold_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.stepR_ran_mono'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.stepR_ran_mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.stepR_pending'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.stepR_pending

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.fold_ran'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.fold_ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.syncProp_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.syncProp_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.syncProp_ran'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.syncProp_ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.syncProp_dirty'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.syncProp_dirty

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.syncs_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.syncs_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.syncAll_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.syncAll_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.turn_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.turn_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.batch_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.batch_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.flush_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.flush_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.start_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.start_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.create_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.create_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.reach_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.reach_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.reactive_writes_ok'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.reactive_writes_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.settled_clean'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.settled_clean

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.change_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.change_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.later_write_reruns'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.later_write_reruns

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.batch_runs_dirty'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.batch_runs_dirty

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.mem_order'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.mem_order

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.mem_reads'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.mem_reads

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.dependencies_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.dependencies_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.store_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.store_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.prop_known'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.prop_known

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.prop_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.prop_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.dollar_props_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.dollar_props_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.implicit_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.implicit_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.marks_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.marks_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.setSrc_marks'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.setSrc_marks

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.execTop_marks'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.execTop_marks

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.syncAll_marks'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.syncAll_marks

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.server_events'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.server_events

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.execTop_append'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.execTop_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.server_inst'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.server_inst

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.server_once'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.server_once

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.Examples.accepted'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.Examples.accepted

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.Examples.st1_reach'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.Examples.st1_reach

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.Examples.st1_settled'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.Examples.st1_settled

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.event_one_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.event_one_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.execTop_events'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.execTop_events

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.flush_append'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.flush_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.module_runs_once'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.module_runs_once

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.implicit_not_module'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.implicit_not_module

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy06.prop_not_module'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy06.prop_not_module
