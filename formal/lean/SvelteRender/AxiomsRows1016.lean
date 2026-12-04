/-
  Annex D.6 (SvelteRender), rows 10, 14, 15 and 16 of the coverage table: axiom audit. Each
  `#guard_msgs` fails the build if a theorem of `SvelteRender/Rows1016*.lean`
  (sec-annex-d-render-rows-1016) depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of those files is listed
  here (sec-annex-d-lean-checking).
-/
import SvelteRender.Rows1016Store
import SvelteRender.Rows1016Sim
import SvelteRender.Rows1016Main
import SvelteRender.Rows1016Context

/-- info: 'SvelteRender.Upd.Ext.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.Ext.refl

/-- info: 'SvelteRender.Upd.Ext.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.Ext.trans

/-- info: 'SvelteRender.Upd.Ext.append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.Ext.append

/-- info: 'SvelteRender.Upd.Ext.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.Ext.agree

/-- info: 'SvelteRender.Upd.chainOf_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.chainOf_agree

/-- info: 'SvelteRender.Upd.nearest_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.nearest_agree

/-- info: 'SvelteRender.Upd.chainOf_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.chainOf_ext

/-- info: 'SvelteRender.Upd.CtxOk.ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.CtxOk.ext

/-- info: 'SvelteRender.Upd.chainOpt_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.chainOpt_ext

/-- info: 'SvelteRender.Upd.nearest_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.nearest_chain

/-- info: 'SvelteRender.Upd.nearestOpt_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.nearestOpt_chain

/-- info: 'SvelteRender.Upd.chainOf_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.chainOf_rec

/-- info: 'SvelteRender.Upd.storeOf_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.storeOf_length

/-- info: 'SvelteRender.Upd.topOf_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.topOf_ok

/-- info: 'SvelteRender.Upd.storeOf_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.storeOf_wf

/-- info: 'SvelteRender.Upd.chain_storeOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.chain_storeOf

/-- info: 'SvelteRender.Upd.set_getElem?_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.set_getElem?_ne

/-- info: 'SvelteRender.Upd.set_getElem?_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.set_getElem?_eq

/-- info: 'SvelteRender.Upd.set_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.set_self

/-- info: 'SvelteRender.Upd.ext_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.ext_set

/-- info: 'SvelteRender.Upd.wf_set' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.wf_set

/-- info: 'SvelteRender.Upd.wf_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.wf_append

/-- info: 'SvelteRender.Upd.okN_cur' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Upd.okN_cur

/-- info: 'SvelteRender.Upd.okL_cur' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Upd.okL_cur

/-- info: 'SvelteRender.Upd.corrL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.corrL_append

/-- info: 'SvelteRender.Upd.okL_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Upd.okL_append

/-- info: 'SvelteRender.Upd.corrL_nil_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.corrL_nil_left

/-- info: 'SvelteRender.Upd.corrN_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.corrN_ext

/-- info: 'SvelteRender.Upd.corrL_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.corrL_ext

/-- info: 'SvelteRender.Upd.destroyN_corr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.destroyN_corr

/-- info: 'SvelteRender.Upd.destroyL_corr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.destroyL_corr

/-- info: 'SvelteRender.Upd.markN_corr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.markN_corr

/-- info: 'SvelteRender.Upd.markL_corr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.markL_corr

/-- info: 'SvelteRender.Upd.markN_cur' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.markN_cur

/-- info: 'SvelteRender.Upd.markL_cur' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.markL_cur

/-- info: 'SvelteRender.Upd.runN_sim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.runN_sim

/-- info: 'SvelteRender.Upd.runL_sim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.runL_sim

/-- info: 'SvelteRender.Upd.getMap_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.getMap_eq

/-- info: 'SvelteRender.Upd.len_of_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.len_of_get

/-- info: 'SvelteRender.Upd.nearestOpt_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.nearestOpt_set

/-- info: 'SvelteRender.Upd.stmtM_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.stmtM_eq

/-- info: 'SvelteRender.Upd.scriptM_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.scriptM_eq

/-- info: 'SvelteRender.Upd.stmtM_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.stmtM_ok

/-- info: 'SvelteRender.Upd.scriptM_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.scriptM_ok

/-- info: 'SvelteRender.Upd.selM_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.selM_none

/-- info: 'SvelteRender.Upd.selM_none0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.selM_none0

/-- info: 'SvelteRender.Upd.inst_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.inst_sim

/-- info: 'SvelteRender.Upd.instL_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.instL_sim

/-- info: 'SvelteRender.Upd.selM_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.selM_sim

/-- info: 'SvelteRender.Upd.keeps_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.keeps_some

/-- info: 'SvelteRender.Upd.hasAlt_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.hasAlt_some

/-- info: 'SvelteRender.Upd.destroyBr_corr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.destroyBr_corr

/-- info: 'SvelteRender.Upd.trav_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.trav_sim

/-- info: 'SvelteRender.Upd.travL_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.travL_sim

/-- info: 'SvelteRender.Upd.mount_store' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.mount_store

/-- info: 'SvelteRender.Upd.sim_mount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.sim_mount

/-- info: 'SvelteRender.Upd.sim_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.sim_set

/-- info: 'SvelteRender.Upd.sim_flush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.sim_flush

/-- info: 'SvelteRender.Upd.sim_unmount' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.sim_unmount

/-- info: 'SvelteRender.Upd.sim_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.sim_op

/-- info: 'SvelteRender.Upd.machine_updates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.machine_updates

/-- info: 'SvelteRender.Upd.machine_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.machine_reach

/-- info: 'SvelteRender.Upd.updE_erased' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.updE_erased

/-- info: 'SvelteRender.Upd.updL_erased' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.updL_erased

/-- info: 'SvelteRender.Upd.upd_mount' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.upd_mount

/-- info: 'SvelteRender.Upd.tinv_flush' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.tinv_flush

/-- info: 'SvelteRender.Upd.tinv_reach' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.tinv_reach

/-- info: 'SvelteRender.Upd.machine_flushed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.machine_flushed

/-- info: 'SvelteRender.Upd.tdL_no_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.tdL_no_run

/-- info: 'SvelteRender.Upd.instSel_no_run'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.instSel_no_run'

/-- info: 'SvelteRender.Upd.updE_no_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.updE_no_run

/-- info: 'SvelteRender.Upd.updL_no_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.updL_no_run

/-- info: 'SvelteRender.Upd.flushL_all_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.flushL_all_run

/-- info: 'SvelteRender.Upd.step_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.step_runs

/-- info: 'SvelteRender.Upd.flush_events' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.flush_events

/-- info: 'SvelteRender.Upd.machine_flush_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.machine_flush_order

/-- info: 'SvelteRender.Upd.flushM_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.flushM_none

/-- info: 'SvelteRender.Upd.machine_flush_phases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.machine_flush_phases

/-- info: 'SvelteRender.Upd.ext_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.ext_op

/-- info: 'SvelteRender.Upd.machine_store' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.machine_store

/-- info: 'SvelteRender.Upd.sim_sets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.sim_sets

/-- info: 'SvelteRender.Upd.treeSets_effs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Upd.treeSets_effs

/-- info: 'SvelteRender.Upd.machine_flush_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.machine_flush_same

/-- info: 'SvelteRender.Upd.machine_unmount_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.machine_unmount_spec

/-- info: 'SvelteRender.Upd.machine_flush_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.machine_flush_render

/-- info: 'SvelteRender.Upd.machine_d1_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.machine_d1_mount

/-- info: 'SvelteRender.Upd.machine_d1_unmount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.machine_d1_unmount

/-- info: 'SvelteRender.Upd.tdL_no_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.tdL_no_read

/-- info: 'SvelteRender.Upd.destroyBranch_no_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.destroyBranch_no_read

/-- info: 'SvelteRender.Upd.updE_reads_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.updE_reads_erase

/-- info: 'SvelteRender.Upd.updL_reads_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.updL_reads_erase

/-- info: 'SvelteRender.Upd.runScript_upd_ev' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Upd.runScript_upd_ev

/-- info: 'SvelteRender.Upd.inst_upd_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.inst_upd_reads

/-- info: 'SvelteRender.Upd.instL_upd_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.instL_upd_reads

/-- info: 'SvelteRender.Upd.instSel_upd_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.instSel_upd_reads

/-- info: 'SvelteRender.Upd.machine_flush_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Upd.machine_flush_reads
