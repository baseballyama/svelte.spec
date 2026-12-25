/-
  Annex D.6 (SvelteRender), render integration: axiom audit. Each `#guard_msgs` fails the build if
  a theorem of the render integration models (sec-annex-d-render-integration) depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example
  `sorryAx`. Every theorem of `SvelteRender/Integ*.lean` is listed here
  (sec-annex-d-lean-checking).
-/
import SvelteRender.IntegAttach
import SvelteRender.IntegDirectives
import SvelteRender.IntegLife
import SvelteRender.IntegRender
import SvelteRender.IntegStyle
import SvelteRender.IntegTree

/-- info: 'SvelteRender.Integ.att_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.att_fold

/-- info: 'SvelteRender.Integ.component_attach_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.component_attach_first

/-- info: 'SvelteRender.Integ.spread_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.spread_same

/-- info: 'SvelteRender.Integ.getP_att' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.getP_att

/-- info: 'SvelteRender.Integ.getP_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.getP_of_mem

/-- info: 'SvelteRender.Integ.getP_att_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.getP_att_of_mem

/-- info: 'SvelteRender.Integ.mem_setEff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.mem_setEff

/-- info: 'SvelteRender.Integ.lookupEff_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.lookupEff_mem

/-- info: 'SvelteRender.Integ.fold_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.fold_stable

/-- info: 'SvelteRender.Integ.spread_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.spread_stable

/-- info: 'SvelteRender.Integ.first_synced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.first_synced

/-- info: 'SvelteRender.Integ.spreadRun_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.spreadRun_stable

/-- info: 'SvelteRender.Integ.attProps_compProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.attProps_compProps

/-- info: 'SvelteRender.Integ.nodup_att_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.nodup_att_keys

/-- info: 'SvelteRender.Integ.component_attach_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.component_attach_stable

/-- info: 'SvelteRender.Integ.runsL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.runsL_append

/-- info: 'SvelteRender.Integ.tdsL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.tdsL_append

/-- info: 'SvelteRender.Integ.runsL_flatMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.runsL_flatMap

/-- info: 'SvelteRender.Integ.tdsL_flatMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.tdsL_flatMap

/-- info: 'SvelteRender.Integ.tds_nil_of_runs_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.tds_nil_of_runs_nil

/-- info: 'SvelteRender.Integ.tdsL_nil_of_runsL_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.tdsL_nil_of_runsL_nil

/-- info: 'SvelteRender.Integ.tds_eq_runs_of_flat' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.tds_eq_runs_of_flat

/-- info: 'SvelteRender.Integ.tdsL_eq_runsL_of_flat' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.tdsL_eq_runsL_of_flat

/-- info: 'SvelteRender.Integ.flatL_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Integ.flatL_append

/-- info: 'SvelteRender.Integ.flatL_flatMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.flatL_flatMap

/-- info: 'SvelteRender.Integ.flatL_step5' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.flatL_step5

/-- info: 'SvelteRender.Integ.flatL_step7' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.flatL_step7

/-- info: 'SvelteRender.Integ.flatL_deferred' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.flatL_deferred

/-- info: 'SvelteRender.Integ.flatL_effects' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Integ.flatL_effects

/-- info: 'SvelteRender.Integ.inst_flat' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.inst_flat

/-- info: 'SvelteRender.Integ.instL_flat' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.instL_flat

/-- info: 'SvelteRender.Integ.destroy_order_derived' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.destroy_order_derived

/-- info: 'SvelteRender.Integ.step5_plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.step5_plain

/-- info: 'SvelteRender.Integ.step7_plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.step7_plain

/-- info: 'SvelteRender.Integ.deferred_plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.deferred_plain

/-- info: 'SvelteRender.Integ.dirsOf_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.dirsOf_cons

/-- info: 'SvelteRender.Integ.step7_items' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.step7_items

/-- info: 'SvelteRender.Integ.step5_items' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.step5_items

/-- info: 'SvelteRender.Integ.deferred_items' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.deferred_items

/-- info: 'SvelteRender.Integ.effects_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.effects_runs

/-- info: 'SvelteRender.Integ.inst_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.inst_runs

/-- info: 'SvelteRender.Integ.instL_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.instL_runs

/-- info: 'SvelteRender.Integ.mem_runsL_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.mem_runsL_flatMap

/-- info: 'SvelteRender.Integ.mem_runsL_instL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.mem_runsL_instL

/-- info: 'SvelteRender.Integ.effs_instL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.effs_instL

/-- info: 'SvelteRender.Integ.intros_instL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.intros_instL

/-- info: 'SvelteRender.Integ.ref_bindThis_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.ref_bindThis_mem

/-- info: 'SvelteRender.Integ.ref_intro_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.ref_intro_mem

/-- info: 'SvelteRender.Integ.deferred_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.deferred_only

/-- info: 'SvelteRender.Integ.intros_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.intros_only

/-- info: 'SvelteRender.Integ.introsL_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.introsL_only

/-- info: 'SvelteRender.Integ.ref_bindThis_before_intro' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.ref_bindThis_before_intro

/-- info: 'SvelteRender.Integ.spec_intro_before_bindThis' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.spec_intro_before_bindThis

/-- info: 'SvelteRender.Integ.runs_el' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.runs_el

/-- info: 'SvelteRender.Integ.bindThis_placement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.bindThis_placement

/-- info: 'SvelteRender.Integ.listener_requirements_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.listener_requirements_conflict

/-- info: 'SvelteRender.Integ.mem_sync_instL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.mem_sync_instL

/-- info: 'SvelteRender.Integ.listen_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.listen_mem

/-- info: 'SvelteRender.Integ.dirRun_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.dirRun_mem

/-- info: 'SvelteRender.Integ.dir_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.dir_mem

/-- info: 'SvelteRender.Integ.listen_before_dirs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.listen_before_dirs

/-- info: 'SvelteRender.Integ.pre_before_dirs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.pre_before_dirs

/-- info: 'SvelteRender.Integ.getMap_cur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.getMap_cur

/-- info: 'SvelteRender.Integ.mountW_cur' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.mountW_cur

/-- info: 'SvelteRender.Integ.wrap_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.wrap_phase

/-- info: 'SvelteRender.Integ.doCall_inst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.doCall_inst

/-- info: 'SvelteRender.Integ.script_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.script_phase

/-- info: 'SvelteRender.Integ.flush_phase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.flush_phase

/-- info: 'SvelteRender.Integ.mountW_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.mountW_shape

/-- info: 'SvelteRender.Integ.mount_flush_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.mount_flush_log

/-- info: 'SvelteRender.Integ.runCalls_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.runCalls_append

/-- info: 'SvelteRender.Integ.runCalls_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.runCalls_keep

/-- info: 'SvelteRender.Integ.get_after_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.get_after_set

/-- info: 'SvelteRender.Integ.dispatch_null' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.dispatch_null

/-- info: 'SvelteRender.Integ.handlers_throw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.handlers_throw

/-- info: 'SvelteRender.Integ.flushD_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.flushD_nil

/-- info: 'SvelteRender.Integ.noOutro_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.noOutro_key

/-- info: 'SvelteRender.Integ.noOutro_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.noOutro_step

/-- info: 'SvelteRender.Integ.bind_this_no_outro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.bind_this_no_outro

/-- info: 'SvelteRender.Integ.outro_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.outro_keeps

/-- info: 'SvelteRender.Integ.finish_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.finish_order

/-- info: 'SvelteRender.Integ.resume_bind_this_null' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Integ.resume_bind_this_null

/-- info: 'SvelteRender.Integ.marksL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.marksL_append

/-- info: 'SvelteRender.Integ.constBinds_noDecl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.constBinds_noDecl

/-- info: 'SvelteRender.Integ.snippetBinds_noDecl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.snippetBinds_noDecl

/-- info: 'SvelteRender.Integ.fragScope_noDecl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.fragScope_noDecl

/-- info: 'SvelteRender.Integ.noDecl_tr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.noDecl_tr

/-- info: 'SvelteRender.Integ.noDecl_trL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.noDecl_trL

/-- info: 'SvelteRender.Integ.rNode_marker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.rNode_marker

/-- info: 'SvelteRender.Integ.depthL_le_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.depthL_le_of_mem

/-- info: 'SvelteRender.Integ.rNode_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.rNode_tr

/-- info: 'SvelteRender.Integ.rNode_trSel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.rNode_trSel

/-- info: 'SvelteRender.Integ.rList_trL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.rList_trL

/-- info: 'SvelteRender.Integ.render_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.render_marks

/-- info: 'SvelteRender.Integ.render_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.render_loc

/-- info: 'SvelteRender.Integ.tdE_destroy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.tdE_destroy

/-- info: 'SvelteRender.Integ.tdL_destroy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.tdL_destroy

/-- info: 'SvelteRender.Integ.unmount_destroy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.unmount_destroy

/-- info: 'SvelteRender.Integ.splitTop_semicolon' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Integ.splitTop_semicolon

/-- info: 'SvelteRender.Integ.styleDecls_reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.styleDecls_reserved

/-- info: 'SvelteRender.Integ.inherit_cons_none' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Integ.inherit_cons_none

/-- info: 'SvelteRender.Integ.inst_events_inherit' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Integ.inst_events_inherit

/-- info: 'SvelteRender.Integ.instL_events_inherit' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Integ.instL_events_inherit

/-- info: 'SvelteRender.Integ.instSel_events_inherit' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Integ.instSel_events_inherit

/-- info: 'SvelteRender.Integ.xev_expand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.xev_expand

/-- info: 'SvelteRender.Integ.xevL_expand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.xevL_expand

/-- info: 'SvelteRender.Integ.xevSel_expand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.xevSel_expand

/-- info: 'SvelteRender.Integ.xmount_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.xmount_read

/-- info: 'SvelteRender.Integ.render_tree_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.render_tree_example

/-! ### SvelteRender.IntegLife -/

/-- info: 'SvelteRender.Integ.setOut_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.setOut_ids

/-- info: 'SvelteRender.Integ.setOut_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.setOut_filter

/-- info: 'SvelteRender.Integ.mem_setOut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.mem_setOut

/-- info: 'SvelteRender.Integ.setOut_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.setOut_lt

/-- info: 'SvelteRender.Integ.outro_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.outro_key

/-- info: 'SvelteRender.Integ.outro_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.outro_finish

/-- info: 'SvelteRender.Integ.outro_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.outro_step

/-- info: 'SvelteRender.Integ.bind_this_outro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.bind_this_outro

/-- info: 'SvelteRender.Integ.finish_keeps_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Integ.finish_keeps_bound
