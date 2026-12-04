/-
  Annex D.6 (SvelteRender), rows 10, 14, 15 and 16 of the coverage table: axiom audit of
  `SvelteRender/Rows1016Quiet.lean`, `SvelteRender/Rows1016Step.lean`,
  `SvelteRender/Rows1016Head.lean`, `SvelteRender/Rows1016Deps.lean` and
  `SvelteRender/Rows1016HeadAll.lean` (sec-annex-d-render-rows-1016-quiet,
  sec-annex-d-render-rows-1016-step, sec-annex-d-render-rows-1016-head,
  sec-annex-d-render-rows-1016-deps). Each `#guard_msgs` fails
  the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of those files is listed
  here (sec-annex-d-lean-checking).
-/
import SvelteRender.Rows1016Quiet
import SvelteRender.Rows1016Step
import SvelteRender.Rows1016Head
import SvelteRender.Rows1016Deps
import SvelteRender.Rows1016HeadAll

/-- info: 'SvelteRender.Link.Fr.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Link.Fr.refl

/-- info: 'SvelteRender.Link.Fr.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Link.Fr.trans

/-- info: 'SvelteRender.Link.tdok_done' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.tdok_done

/-- info: 'SvelteRender.Link.runTeardown_frame' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.runTeardown_frame

/-- info: 'SvelteRender.Link.destroy_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.destroy_frame

/-- info: 'SvelteRender.Link.destroyTop_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.destroyTop_frame

/-- info: 'SvelteRender.Link.pause_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.pause_shape

/-- info: 'SvelteRender.Link.resumeRec_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.resumeRec_shape

/-- info: 'SvelteRender.Link.quiet_tdok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.quiet_tdok

/-- info: 'SvelteRender.Link.quiet_flush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.quiet_flush

/-- info: 'SvelteRender.Link.quiet_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.quiet_set

/-- info: 'SvelteRender.Link.quiet_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.quiet_op

/-- info: 'SvelteRender.Link.quiet_op_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.quiet_op_ev

/-- info: 'SvelteRender.Link.quiet_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.quiet_ops

/-- info: 'SvelteRender.Link.flushLoop_ok_sched' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.flushLoop_ok_sched

/-- info: 'SvelteRender.Link.flush_ok_sched' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.flush_ok_sched

/-- info: 'SvelteRender.Link.quiet_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.quiet_mount

/-- info: 'SvelteRender.Link.machine_ops_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_ops_settled

/-- info: 'SvelteRender.Link.machine_ops_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_ops_silent

/-- info: 'SvelteRender.Link.machine_ops_lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_ops_lifetime

/-- info: 'SvelteRender.Link.suspend_unsettles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.suspend_unsettles

/-- info: 'SvelteRender.Link.tdL_all_td' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.tdL_all_td

/-- info: 'SvelteRender.Link.filter_tdL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.filter_tdL

/-- info: 'SvelteRender.Link.updE_td' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.updE_td

/-- info: 'SvelteRender.Link.updL_td' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.updL_td

/-- info: 'SvelteRender.Link.step_td' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.step_td

/-- info: 'SvelteRender.Link.sizeE_erase' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Link.sizeE_erase

/-- info: 'SvelteRender.Link.sizeL_erase' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Link.sizeL_erase

/-- info: 'SvelteRender.Link.swE_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.swE_erase

/-- info: 'SvelteRender.Link.swL_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.swL_erase

/-- info: 'SvelteRender.Link.swE_at' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.swE_at

/-- info: 'SvelteRender.Link.swL_at' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.swL_at

/-- info: 'SvelteRender.Link.swE_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.swE_range

/-- info: 'SvelteRender.Link.swL_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.swL_range

/-- info: 'SvelteRender.Link.range_live_tds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.range_live_tds

/-- info: 'SvelteRender.Link.destroys_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.destroys_branches

/-- info: 'SvelteRender.Link.flatMap_congr_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.flatMap_congr_mem

/-- info: 'SvelteRender.Link.tdsOf_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.tdsOf_erase

/-- info: 'SvelteRender.Link.machine_step_teardowns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_step_teardowns

/-- info: 'SvelteRender.Upd.mount_step_no_td' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.mount_step_no_td

/-- info: 'SvelteRender.Upd.machine_flush_teardowns_d1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.machine_flush_teardowns_d1

/-- info: 'SvelteRender.Unify.sbind_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Unify.sbind_ok

/-- info: 'SvelteRender.Unify.spure_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Unify.spure_ok

/-- info: 'SvelteRender.Unify.lowerFragU_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.lowerFragU_split

/-- info: 'SvelteRender.Unify.lowerDeclsU_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.lowerDeclsU_decl

/-- info: 'SvelteRender.Unify.lowerSpecialsU_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.lowerSpecialsU_special

/-- info: 'SvelteRender.Unify.cleanN_no_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.cleanN_no_head

/-- info: 'SvelteRender.Unify.cleanN_keeps_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.cleanN_keeps_comp

/-- info: 'SvelteRender.Unify.rList_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.rList_decls

/-- info: 'SvelteRender.Unify.rList_specials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.rList_specials

/-- info: 'SvelteRender.Unify.render_lowered_hoist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.render_lowered_hoist

/-- info: 'SvelteRender.Deps1016.Keep.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Deps1016.Keep.refl

/-- info: 'SvelteRender.Deps1016.Keep.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Deps1016.Keep.trans

/-- info: 'SvelteRender.Deps1016.RanTd.keep' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Deps1016.RanTd.keep

/-- info: 'SvelteRender.Deps1016.set_exc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.set_exc

/-- info: 'SvelteRender.Deps1016.set_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.set_keep

/-- info: 'SvelteRender.Deps1016.runTd_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.runTd_fields

/-- info: 'SvelteRender.Deps1016.runTeardown_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.runTeardown_fields

/-- info: 'SvelteRender.Deps1016.destroyTail_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.destroyTail_keep

/-- info: 'SvelteRender.Deps1016.destroy_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.destroy_keep

/-- info: 'SvelteRender.Deps1016.destroyKids_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.destroyKids_keep

/-- info: 'SvelteRender.Deps1016.destroyTop_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.destroyTop_keep

/-- info: 'SvelteRender.Deps1016.fresh_ranTd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.fresh_ranTd

/-- info: 'SvelteRender.Deps1016.isDirtyEff_keep' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Deps1016.isDirtyEff_keep

/-- info: 'SvelteRender.Deps1016.execEff_exc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.execEff_exc

/-- info: 'SvelteRender.Deps1016.scheduleEffect_exc' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Deps1016.scheduleEffect_exc

/-- info: 'SvelteRender.Deps1016.selfInval_exc' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Deps1016.selfInval_exc

/-- info: 'SvelteRender.Deps1016.runEff_exc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.runEff_exc

/-- info: 'SvelteRender.Deps1016.runBody_ranTd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.runBody_ranTd

/-- info: 'SvelteRender.Deps1016.runEffect_ranTd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.runEffect_ranTd

/-- info: 'SvelteRender.Deps1016.visit_ranTd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.visit_ranTd

/-- info: 'SvelteRender.Deps1016.foldl_visit_ranTd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.foldl_visit_ranTd

/-- info: 'SvelteRender.Deps1016.step_ranTd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.step_ranTd

/-- info: 'SvelteRender.Deps1016.flushLoop_ranTd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.flushLoop_ranTd

/-- info: 'SvelteRender.Deps1016.flush_ranTd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.flush_ranTd

/-- info: 'SvelteRender.Deps1016.resumeRec_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.resumeRec_keep

/-- info: 'SvelteRender.Deps1016.flush_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.flush_reach

/-- info: 'SvelteRender.Deps1016.dop_ranTd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.dop_ranTd

/-- info: 'SvelteRender.Deps1016.dop_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.dop_reach

/-- info: 'SvelteRender.Deps1016.init_ranTd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.init_ranTd

/-- info: 'SvelteRender.Deps1016.dops_ranTd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.dops_ranTd

/-- info: 'SvelteRender.Deps1016.ranTd_flush_not_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.ranTd_flush_not_error

/-- info: 'SvelteRender.Deps1016.readsP_noThrow' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Deps1016.readsP_noThrow

/-- info: 'SvelteRender.Deps1016.graphOfD_hyp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.graphOfD_hyp

/-- info: 'SvelteRender.Deps1016.graphOfD_teardown' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.graphOfD_teardown

/-- info: 'SvelteRender.Deps1016.tree_ranTd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Deps1016.tree_ranTd

/-- info: 'SvelteRender.Unify.lowerSpecialsU_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.lowerSpecialsU_heads

/-- info: 'SvelteRender.Unify.headL_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.headL_special

/-- info: 'SvelteRender.Unify.rList_heads_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.rList_heads_of

/-- info: 'SvelteRender.Unify.render_lowered_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.render_lowered_heads
