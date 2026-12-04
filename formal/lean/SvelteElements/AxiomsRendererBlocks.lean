/-
  Annex D.12 (SvelteElements): axiom audit of `SvelteElements/RendererBlocks.lean`,
  `RendererBlocksStore.lean`, `RendererBlocksProofs.lean` and `RendererBlocksRun.lean`
  (sec-annex-d-elements-rblocks): updates that create, move and remove nodes, and the destruction
  of block content, as renderer programs derived from the client model. Each `#guard_msgs` fails
  the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of these files is listed
  here (sec-annex-d-lean-checking).
-/
import SvelteElements.RendererBlocksRun

/-- info: 'SvelteElements.Ext.Blk.stripL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.stripL_append

/-- info: 'SvelteElements.Ext.Blk.tOfInstL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.tOfInstL_append

/-- info: 'SvelteElements.Ext.Blk.strip_iOfInst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.strip_iOfInst

/-- info: 'SvelteElements.Ext.Blk.stripL_iOfInstL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.stripL_iOfInstL

/-- info: 'SvelteElements.Ext.Blk.pos_mem_posT' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.pos_mem_posT

/-- info: 'SvelteElements.Ext.Blk.posL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.posL_append

/-- info: 'SvelteElements.Ext.Blk.idPosL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idPosL_append

/-- info: 'SvelteElements.Ext.Blk.mem_posL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.mem_posL

/-- info: 'SvelteElements.Ext.Blk.map_pos_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.map_pos_sub

/-- info: 'SvelteElements.Ext.Blk.pnOf_pos' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.pnOf_pos

/-- info: 'SvelteElements.Ext.Blk.sizeT_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.sizeT_pos

/-- info: 'SvelteElements.Ext.Blk.iOf_pnOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.iOf_pnOf

/-- info: 'SvelteElements.Ext.Blk.iOfL_pnOfL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.iOfL_pnOfL

/-- info: 'SvelteElements.Ext.Blk.map_pos_pnOfL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.map_pos_pnOfL

/-- info: 'SvelteElements.Ext.Blk.posT_pnOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.posT_pnOf

/-- info: 'SvelteElements.Ext.Blk.posL_pnOfL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.posL_pnOfL

/-- info: 'SvelteElements.Ext.Blk.nodup_posT_pnOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.nodup_posT_pnOf

/-- info: 'SvelteElements.Ext.Blk.nodup_posL_pnOfL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.nodup_posL_pnOfL

/-- info: 'SvelteElements.Ext.Blk.idPosT_pnOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idPosT_pnOf

/-- info: 'SvelteElements.Ext.Blk.idPosL_pnOfL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idPosL_pnOfL

/-- info: 'SvelteElements.Ext.Blk.laysP_frame' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.laysP_frame

/-- info: 'SvelteElements.Ext.Blk.laysPL_frame' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.laysPL_frame

/-- info: 'SvelteElements.Ext.Blk.laysPL_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.laysPL_mem

/-- info: 'SvelteElements.Ext.Blk.laysPL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.laysPL_append

/-- info: 'SvelteElements.Ext.Blk.laysP_rec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.laysP_rec

/-- info: 'SvelteElements.Ext.Blk.eraseN_append_not_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.eraseN_append_not_mem

/-- info: 'SvelteElements.Ext.Blk.eraseN_cons_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.eraseN_cons_self

/-- info: 'SvelteElements.Ext.Blk.insBefore_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.insBefore_none

/-- info: 'SvelteElements.Ext.Blk.insertX_child' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.insertX_child

/-- info: 'SvelteElements.Ext.Blk.remove_child' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.remove_child

/-- info: 'SvelteElements.Ext.Blk.okInsertX_child' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.okInsertX_child

/-- info: 'SvelteElements.Ext.Blk.mountP_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.mountP_ref

/-- info: 'SvelteElements.Ext.Blk.mountPL_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.mountPL_ref

/-- info: 'SvelteElements.Ext.Blk.pick_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.pick_some

/-- info: 'SvelteElements.Ext.Blk.pick_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.pick_none

/-- info: 'SvelteElements.Ext.Blk.map_pos_sublist' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.map_pos_sublist

/-- info: 'SvelteElements.Ext.Blk.mem_idPosL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.mem_idPosL

/-- info: 'SvelteElements.Ext.Blk.posT_sub_avail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.posT_sub_avail

/-- info: 'SvelteElements.Ext.Blk.posL_rest_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.posL_rest_sub

/-- info: 'SvelteElements.Ext.Blk.nodup_avail_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.nodup_avail_split

/-- info: 'SvelteElements.Ext.Blk.removeAll_ref' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.removeAll_ref

/-- info: 'SvelteElements.Ext.Blk.compat_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.compat_text

/-- info: 'SvelteElements.Ext.Blk.compat_elem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.compat_elem

/-- info: 'SvelteElements.Ext.Blk.patchP_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.patchP_ref

/-- info: 'SvelteElements.Ext.Blk.updL_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.updL_ref

/-- info: 'SvelteElements.Ext.Blk.laysP_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.laysP_view

/-- info: 'SvelteElements.Ext.Blk.laysPL_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.laysPL_view

/-- info: 'SvelteElements.Ext.Blk.inv_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.inv_mount

/-- info: 'SvelteElements.Ext.Blk.inv_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.inv_upd

/-- info: 'SvelteElements.Ext.Blk.inv_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.inv_view

/-- info: 'SvelteElements.Ext.Blk.lastOr_append_singleton' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.lastOr_append_singleton

/-- info: 'SvelteElements.Ext.Blk.lastOr_map' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.lastOr_map

/-- info: 'SvelteElements.Ext.Blk.chain_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.chain_ref

/-- info: 'SvelteElements.Ext.Blk.run_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.run_store

/-- info: 'SvelteElements.Ext.Blk.cRun_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.cRun_reach

/-- info: 'SvelteElements.Ext.Blk.cRun_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.cRun_last

/-- info: 'SvelteElements.Ext.Blk.run_client_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.run_client_store

/-- info: 'SvelteElements.Ext.Blk.run_update_store_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.run_update_store_render

/-- info: 'SvelteElements.Ext.Blk.idsIL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idsIL_append

/-- info: 'SvelteElements.Ext.Blk.idPosT_fst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idPosT_fst

/-- info: 'SvelteElements.Ext.Blk.idPosL_fst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idPosL_fst

/-- info: 'SvelteElements.Ext.Blk.idPosT_pos' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idPosT_pos

/-- info: 'SvelteElements.Ext.Blk.idPosL_pos' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idPosL_pos

/-- info: 'SvelteElements.Ext.Blk.laysP_exists' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.laysP_exists

/-- info: 'SvelteElements.Ext.Blk.laysPL_exists' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.laysPL_exists

/-- info: 'SvelteElements.Ext.Blk.idsI_inst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idsI_inst

/-- info: 'SvelteElements.Ext.Blk.idsI_instL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.idsI_instL

/-- info: 'SvelteElements.Ext.Blk.upd_new_nodes_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.upd_new_nodes_new

/-- info: 'SvelteElements.Ext.Blk.compat_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.compat_id

/-- info: 'SvelteElements.Ext.Blk.resP_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.resP_pos

/-- info: 'SvelteElements.Ext.Blk.eq_of_id_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.eq_of_id_nodup

/-- info: 'SvelteElements.Ext.Blk.resL_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Blk.resL_keeps
