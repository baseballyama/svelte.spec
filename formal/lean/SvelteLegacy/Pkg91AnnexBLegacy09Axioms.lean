/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-09): the axiom audit of the theorems of
  SvelteLegacy/Pkg91AnnexBLegacy09*.lean. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem
  of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteLegacy.Pkg91AnnexBLegacy09Command
import SvelteLegacy.Pkg91AnnexBLegacy09Examples

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.callsOf_append'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.callsOf_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Grows.refl'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Grows.refl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Grows.trans'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Grows.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.grows_out'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.grows_out

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.grows_stmt'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.grows_stmt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.grows_foldl'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.grows_foldl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.grows_callFn'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.grows_callFn

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.grows_callVal'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.grows_callVal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.grows_act'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.grows_act

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.run_grows'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.run_grows

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.runs_other'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.runs_other

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.callFn_log'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.callFn_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.callVal_log'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.callVal_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.run_accepts'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.run_accepts

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.run_rejects'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.run_rejects

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.runs_stop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.runs_stop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.runs_wf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.runs_wf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.run_imm'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.run_imm

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.runs_imm'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.runs_imm

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.invokeL_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.invokeL_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.invokeL_some'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.invokeL_some

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.nodes_some'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.nodes_some

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.nodes_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.nodes_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.dispatch_turn'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.dispatch_turn

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.chain_mem'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.chain_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.chain_nodup'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.chain_nodup

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.path_nodup'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.path_nodup

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.mem_atNode'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.mem_atNode

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.plan_mem'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.plan_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.outside_pairwise'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.outside_pairwise

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.plan_capture'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.plan_capture

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.id_inj'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.id_inj

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.plan_ids'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.plan_ids

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.reach_turn'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.reach_turn

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.fire_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.fire_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.dispatch_grows'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.dispatch_grows

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.runs_frame'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.runs_frame

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.lowerDir_facts'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.lowerDir_facts

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.mem_lowerDirs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.mem_lowerDirs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.lowerDirs_append'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.lowerDirs_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.split_at'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.split_at

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.lowerDirs_ids'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.lowerDirs_ids

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.mem_specialsLis'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.mem_specialsLis

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.mem_elsLis'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.mem_elsLis

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.mem_unit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.mem_unit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.unit_id'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.unit_id

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.specials_ids'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.specials_ids

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.els_ids'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.els_ids

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.unit_ids'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.unit_ids

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.filter_all'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.filter_all

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.filter_none'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.filter_none

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.lowerDirs_tgt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.lowerDirs_tgt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.elsLis_tgt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.elsLis_tgt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.unit_element'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.unit_element

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.ofInst_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.ofInst_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Inv.dir_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Inv.dir_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Inv.inst_lt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Inv.inst_lt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.unit_ofInst'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.unit_ofInst

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.inv_init'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.inv_init

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.inv_same'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.inv_same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.inv_step'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.inv_step

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.inv_steps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.inv_steps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.reach_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.reach_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.reach_steps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.reach_steps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Inv.ids'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Inv.ids

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.split_order'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.split_order

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.element_listeners'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.element_listeners

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.directive_listener'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.directive_listener

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.absent_silent'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.absent_silent

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.on_added'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.on_added

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.on_called'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.on_called

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.atNode_split'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.atNode_split

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.hostOf_el'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.hostOf_el

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.element_path'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.element_path

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.on_element'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.on_element

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.turn_order'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.turn_order

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.listeners_source_order'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.listeners_source_order

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.stmts_keep'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.stmts_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.keeps_of'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.keeps_of

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.on_before_binding'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.on_before_binding

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.on_after_binding'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.on_after_binding

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.on_multiple'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.on_multiple

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.handler_dynamic'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.handler_dynamic

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.handler_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.handler_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.removed'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.removed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.media_removed'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.media_removed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.special_added'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.special_added

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.special_called'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.special_called

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.special_removed'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.special_removed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.capture_option'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.capture_option

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.capture_first'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.capture_first

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.not_capture_target'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.not_capture_target

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.passive_option'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.passive_option

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.passive_no_effect'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.passive_no_effect

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.passive_dispatch'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.passive_dispatch

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.nonpassive_option'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.nonpassive_option

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.stmts_canceled'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.stmts_canceled

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.nonpassive_prevents'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.nonpassive_prevents

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.trusted_only'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.trusted_only

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.trusted_accepts'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.trusted_accepts

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.lowerDirs_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.lowerDirs_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.unit_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.unit_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.chain_congr'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.chain_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.steps_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.steps_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.lowerDir_mods'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.lowerDir_mods

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.duplicate_same'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.duplicate_same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.duplicate_once'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.duplicate_once

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.mapDirs_id'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.mapDirs_id

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.runes_same'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.runes_same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.runSegs_state'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.runSegs_state

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Examples.reachSt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Examples.reachSt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Examples.hostInput'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Examples.hostInput

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Examples.notStopped_of'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Examples.notStopped_of

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.follows_mono'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.follows_mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.freshIn_steady'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.freshIn_steady

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Component.foldl_congr_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Component.foldl_congr_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Component.value_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Component.value_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Component.runDir_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Component.runDir_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Component.mem_zipIdx_fst'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Component.mem_zipIdx_fst

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Component.deliver_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Component.deliver_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Component.run_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Component.run_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Component.deliver_modes'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Component.deliver_modes

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Component.comp_runes_same'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Component.comp_runes_same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Component.ex_steady'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Component.ex_steady

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy09.Component.segs_state'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy09.Component.segs_state
