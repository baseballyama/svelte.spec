/-
  Annex D.12 (SvelteElements): axiom audit of `SvelteElements/RendererBlocksKeep.lean`,
  `RendererBlocksKeepMount.lean`, `RendererBlocksKeepUpdate.lean`, `RendererBlocksKeepStore.lean`
  and `RendererBlocksArray.lean` (sec-annex-d-elements-rblocks): the update program keeps the
  store node of every node that the client model keeps, along every run, and the array store of
  the front end computes what the reference store computes. Each `#guard_msgs` fails the build if
  a theorem depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. Every theorem of these files is listed here
  (sec-annex-d-lean-checking).
-/
import SvelteElements.RendererBlocksKeepStore
import SvelteElements.RendererBlocksArray

/-- info: 'SvelteElements.Ext.Blk.matchL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.matchL_append

/-- info: 'SvelteElements.Ext.Blk.matchT_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.matchT_mono

/-- info: 'SvelteElements.Ext.Blk.matchL_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.matchL_mono

/-- info: 'SvelteElements.Ext.Blk.matchL_fresh' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.matchL_fresh

/-- info: 'SvelteElements.Ext.Blk.mem_iOfInstL_of_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.mem_iOfInstL_of_mem

/-- info: 'SvelteElements.Ext.Blk.matchL_iOfInstL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.matchL_iOfInstL

/-- info: 'SvelteElements.Ext.Blk.idsI_inst_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idsI_inst_sub

/-- info: 'SvelteElements.Ext.Blk.idsI_instL_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idsI_instL_sub

/-- info: 'SvelteRender.BlkKeep.app_cons_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.app_cons_inj

/-- info: 'SvelteRender.BlkKeep.under_from' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.under_from

/-- info: 'SvelteRender.BlkKeep.underFrom_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.underFrom_succ

/-- info: 'SvelteRender.BlkKeep.underFrom_under' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.underFrom_under

/-- info: 'SvelteRender.BlkKeep.under_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.under_cons

/-- info: 'SvelteRender.BlkKeep.under_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.under_ne

/-- info: 'SvelteRender.BlkKeep.under_ne'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.under_ne'

/-- info: 'SvelteRender.BlkKeep.underFrom_not_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.underFrom_not_self

/-- info: 'SvelteRender.BlkKeep.mapR_get'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.mapR_get'

/-- info: 'SvelteRender.BlkKeep.indexed_get'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.indexed_get'

/-- info: 'SvelteRender.BlkKeep.mem_idsL'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.mem_idsL'

/-- info: 'SvelteRender.BlkKeep.mem_idsL_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.mem_idsL_get

/-- info: 'SvelteRender.BlkKeep.nodup_idsL_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.nodup_idsL_of

/-- info: 'SvelteRender.BlkKeep.idsL_disj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.idsL_disj

/-- info: 'SvelteRender.BlkKeep.hasDup_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.hasDup_false

/-- info: 'SvelteRender.BlkKeep.lookupKey_pos' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.lookupKey_pos

/-- info: 'SvelteRender.BlkKeep.itemAt_pos' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.itemAt_pos

/-- info: 'SvelteRender.BlkKeep.wtItems_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.wtItems_get

/-- info: 'SvelteRender.BlkKeep.wtItems_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.wtItems_of

/-- info: 'SvelteRender.BlkKeep.self_under' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.self_under

/-- info: 'SvelteRender.BlkKeep.mList_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.mList_k

/-- info: 'SvelteRender.BlkKeep.mNode_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.mNode_k

/-- info: 'SvelteRender.BlkKeep.mount_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.mount_k

/-- info: 'SvelteRender.BlkKeep.uok_weaken' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.uok_weaken

/-- info: 'SvelteRender.BlkKeep.uok_path' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.uok_path

/-- info: 'SvelteRender.BlkKeep.uok_fresh' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.uok_fresh

/-- info: 'SvelteRender.BlkKeep.nodup_ids_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.nodup_ids_get

/-- info: 'SvelteRender.BlkKeep.ids_sub_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.ids_sub_get

/-- info: 'SvelteRender.BlkKeep.length_indexed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.length_indexed

/-- info: 'SvelteRender.BlkKeep.uList_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.uList_k

/-- info: 'SvelteRender.BlkKeep.uNode_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.uNode_k

/-- info: 'SvelteRender.BlkKeep.update_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.update_k

/-- info: 'SvelteRender.BlkKeep.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.reach_inv

/-- info: 'SvelteRender.BlkKeep.reach_update_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.BlkKeep.reach_update_match

/-- info: 'SvelteElements.Ext.Blk.iOf_resP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.iOf_resP

/-- info: 'SvelteElements.Ext.Blk.iOfL_resL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.iOfL_resL

/-- info: 'SvelteElements.Ext.Blk.mem_iOfL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.mem_iOfL

/-- info: 'SvelteElements.Ext.Blk.id_iOf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.id_iOf

/-- info: 'SvelteElements.Ext.Blk.idsI_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idsI_head

/-- info: 'SvelteElements.Ext.Blk.map_id_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.map_id_sub

/-- info: 'SvelteElements.Ext.Blk.iOfL_eq_map' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.iOfL_eq_map

/-- info: 'SvelteElements.Ext.Blk.idsIL_iOfL_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idsIL_iOfL_split

/-- info: 'SvelteElements.Ext.Blk.mem_idsI_of_idPosT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.mem_idsI_of_idPosT

/-- info: 'SvelteElements.Ext.Blk.match_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.match_witness

/-- info: 'SvelteElements.Ext.Blk.matchT_remove' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.matchT_remove

/-- info: 'SvelteElements.Ext.Blk.resP_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.resP_keep

/-- info: 'SvelteElements.Ext.Blk.resL_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.resL_keep

/-- info: 'SvelteElements.Ext.Blk.upd_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.upd_keeps

/-- info: 'SvelteElements.Ext.Blk.resChain_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.resChain_snoc

/-- info: 'SvelteElements.Ext.Blk.evChain_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.evChain_snoc

/-- info: 'SvelteElements.Ext.Blk.chain_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.chain_last

/-- info: 'SvelteElements.Ext.Blk.run_update_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.run_update_keeps

/-- info: 'SvelteElements.Ext.Blk.toStore_upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.toStore_upd

/-- info: 'SvelteElements.Ext.Blk.toStore_alloc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.toStore_alloc

/-- info: 'SvelteElements.Ext.Blk.toStore_detach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.toStore_detach

/-- info: 'SvelteElements.Ext.Blk.toStore_insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.toStore_insert

/-- info: 'SvelteElements.Ext.Blk.toStore_foldl_insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.toStore_foldl_insert

/-- info: 'SvelteElements.Ext.Blk.toStore_insertX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.toStore_insertX

/-- info: 'SvelteElements.Ext.Blk.execA_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.execA_sound
