/-
  Annex D.6 (SvelteRender), the instance tree on the reactivity machine and in `render`: axiom
  audit. Each `#guard_msgs` fails the build if a theorem of `SvelteRender/Link*.lean`
  (sec-annex-d-render-link) depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of those files is
  listed here (sec-annex-d-lean-checking).
-/
import SvelteRender.LinkMachine
import SvelteRender.LinkMachineRun
import SvelteRender.LinkMachineFlush
import SvelteRender.LinkMachineMount
import SvelteRender.LinkMachineMain
import SvelteRender.LinkRender
import SvelteRender.LinkHead
import SvelteRender.LinkStyle
import SvelteRender.LinkDestroy

/-- info: 'SvelteRender.Link.lastTitleT_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.lastTitleT_items

/-- info: 'SvelteRender.Link.fragScope_items' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.fragScope_items

/-- info: 'SvelteRender.Link.rNode_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rNode_item

/-- info: 'SvelteRender.Link.rList_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rList_items

/-- info: 'SvelteRender.Link.specials_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.specials_items

/-- info: 'SvelteRender.Link.stripL_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.stripL_items

/-- info: 'SvelteRender.Link.headL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.headL_append

/-- info: 'SvelteRender.Link.rList_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rList_heads

/-- info: 'SvelteRender.Link.rList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rList_append

/-- info: 'SvelteRender.Link.noDecl_trHE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.noDecl_trHE

/-- info: 'SvelteRender.Link.noDecl_compBody' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.noDecl_compBody

/-- info: 'SvelteRender.Link.depthHL_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.depthHL_le

/-- info: 'SvelteRender.Link.rComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rComp

/-- info: 'SvelteRender.Link.rListE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rListE

/-- info: 'SvelteRender.Link.render_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.render_head

/-- info: 'SvelteRender.Link.render_title' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.render_title

/-- info: 'SvelteRender.Link.sizeE_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.sizeE_pos

/-- info: 'SvelteRender.Link.rowsE_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.rowsE_length

/-- info: 'SvelteRender.Link.rowsL_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.rowsL_length

/-- info: 'SvelteRender.Link.kidPos_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.kidPos_ge

/-- info: 'SvelteRender.Link.kidPos_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.kidPos_lt

/-- info: 'SvelteRender.Link.kidPos_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.kidPos_sorted

/-- info: 'SvelteRender.Link.rowsE_par' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rowsE_par

/-- info: 'SvelteRender.Link.rowsL_par' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rowsL_par

/-- info: 'SvelteRender.Link.rowAt_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.rowAt_of

/-- info: 'SvelteRender.Link.seg_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.seg_append

/-- info: 'SvelteRender.Link.seg_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.seg_cons

/-- info: 'SvelteRender.Link.seg_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.seg_lt

/-- info: 'SvelteRender.Link.sorted_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.sorted_eq

/-- info: 'SvelteRender.Link.filter_range_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.filter_range_eq

/-- info: 'SvelteRender.Link.children_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.children_eq

/-- info: 'SvelteRender.Link.seg_par_rowsL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.seg_par_rowsL

/-- info: 'SvelteRender.Link.children_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.children_list

/-- info: 'SvelteRender.Link.children_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.children_user

/-- info: 'SvelteRender.Link.children_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.children_block

/-- info: 'SvelteRender.Link.children_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.children_branch

/-- info: 'SvelteRender.Link.children_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.children_root

/-- info: 'SvelteRender.Link.leafE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.leafE

/-- info: 'SvelteRender.Link.leafL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.leafL

/-- info: 'SvelteRender.Link.Gone.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.Gone.refl

/-- info: 'SvelteRender.Link.Gone.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.Gone.trans

/-- info: 'SvelteRender.Link.destroy_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.destroy_fold

/-- info: 'SvelteRender.Link.destroyTail_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.destroyTail_spec

/-- info: 'SvelteRender.Link.teardown_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.teardown_eq

/-- info: 'SvelteRender.Link.gone_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.gone_tail

/-- info: 'SvelteRender.Link.Gone.after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.Gone.after

/-- info: 'SvelteRender.Link.tdOf_nonuser' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.tdOf_nonuser

/-- info: 'SvelteRender.Link.destroyE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.destroyE

/-- info: 'SvelteRender.Link.destroyL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.destroyL

/-- info: 'SvelteRender.Link.at_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.at_seg

/-- info: 'SvelteRender.Link.tdRow_rowsL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.tdRow_rowsL

/-- info: 'SvelteRender.Link.unmount_machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.unmount_machine

/-- info: 'SvelteRender.Link.branch_machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.branch_machine

/-- info: 'SvelteRender.Link.tdsOf_flushL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.tdsOf_flushL

/-- info: 'SvelteRender.Link.machine_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_mount

/-- info: 'SvelteRender.Link.machine_mount_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_mount_order

/-- info: 'SvelteRender.Link.machine_unmount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_unmount

/-- info: 'SvelteRender.Link.machine_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_branch

/-- info: 'SvelteRender.Link.sublist_runEv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.sublist_runEv

/-- info: 'SvelteRender.Link.step_runs_machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.step_runs_machine

/-- info: 'SvelteRender.Link.tdOf_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.tdOf_eq

/-- info: 'SvelteRender.Link.rowsE_filterMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.rowsE_filterMap

/-- info: 'SvelteRender.Link.rowsL_filterMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.rowsL_filterMap

/-- info: 'SvelteRender.Link.range_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.range_filterMap

/-- info: 'SvelteRender.Link.range'_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.range'_filterMap

/-- info: 'SvelteRender.Link.rows_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.rows_length

/-- info: 'SvelteRender.Link.seg_rows' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.seg_rows

/-- info: 'SvelteRender.Link.out_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.out_rows

/-- info: 'SvelteRender.Link.rowAt_rows_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.rowAt_rows_zero

/-- info: 'SvelteRender.Link.rows_par' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rows_par

/-- info: 'SvelteRender.Link.init_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.init_dead

/-- info: 'SvelteRender.Link.leaf_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.leaf_rows

/-- info: 'SvelteRender.Link.visit_idle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.visit_idle

/-- info: 'SvelteRender.Link.foldl_visit_idle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.foldl_visit_idle

/-- info: 'SvelteRender.Link.runUsers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.runUsers

/-- info: 'SvelteRender.Link.rowsE_td' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rowsE_td

/-- info: 'SvelteRender.Link.rowsL_td' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rowsL_td

/-- info: 'SvelteRender.Link.rows_td' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rows_td

/-- info: 'SvelteRender.Link.userList_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.userList_mem

/-- info: 'SvelteRender.Link.travList_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.travList_mem

/-- info: 'SvelteRender.Link.flushLoop_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.flushLoop_idle

/-- info: 'SvelteRender.Link.userList_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.userList_runs

/-- info: 'SvelteRender.Link.mount_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.mount_flush

/-- info: 'SvelteRender.Link.foldl_skip_dead' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.foldl_skip_dead

/-- info: 'SvelteRender.Link.destroyKids_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.destroyKids_dead

/-- info: 'SvelteRender.Link.runTeardown_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.runTeardown_none

/-- info: 'SvelteRender.Link.commitVers_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.commitVers_nil

/-- info: 'SvelteRender.Link.runBody_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.runBody_spec

/-- info: 'SvelteRender.Link.Made.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.Made.refl

/-- info: 'SvelteRender.Link.Made.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.Made.trans

/-- info: 'SvelteRender.Link.runEffect_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.runEffect_fold

/-- info: 'SvelteRender.Link.made_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.made_run

/-- info: 'SvelteRender.Link.fresh_dead' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Link.fresh_dead

/-- info: 'SvelteRender.Link.made_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.made_node

/-- info: 'SvelteRender.Link.made_user' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.made_user

/-- info: 'SvelteRender.Link.out_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.out_mono

/-- info: 'SvelteRender.Link.out_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.out_head

/-- info: 'SvelteRender.Link.createE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.createE

/-- info: 'SvelteRender.Link.createL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.createL

/-- info: 'SvelteRender.Link.runEv_path' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Link.runEv_path

/-- info: 'SvelteRender.Link.flush_paths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.flush_paths

/-- info: 'SvelteRender.Link.machine_render_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_render_mount

/-- info: 'SvelteRender.Link.machine_render_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_render_step

/-- info: 'SvelteRender.Link.machine_render_unmount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_render_unmount

/-- info: 'SvelteRender.Link.styleState_styleDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.styleState_styleDecls

/-- info: 'SvelteRender.Link.attrsOf_styleDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.attrsOf_styleDecls

/-- info: 'SvelteRender.Link.attrsOf_reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.attrsOf_reserved

/-- info: 'SvelteRender.Link.graphOf_acyclic' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.graphOf_acyclic

/-- info: 'SvelteRender.Link.graphOf_std' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.graphOf_std

/-- info: 'SvelteRender.Link.link_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.link_inv

/-- info: 'SvelteRender.Link.fm_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.fm_congr

/-- info: 'SvelteRender.Link.rowsE_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rowsE_kind

/-- info: 'SvelteRender.Link.rowsL_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rowsL_kind

/-- info: 'SvelteRender.Link.rows_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.rows_kind

/-- info: 'SvelteRender.Link.GoneD.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.GoneD.refl

/-- info: 'SvelteRender.Link.GoneD.dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.GoneD.dead

/-- info: 'SvelteRender.Link.GoneD.of_gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.GoneD.of_gone

/-- info: 'SvelteRender.Link.GoneD.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.GoneD.trans

/-- info: 'SvelteRender.Link.GoneD.after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.GoneD.after

/-- info: 'SvelteRender.Link.Cl.sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.Cl.sub

/-- info: 'SvelteRender.Link.TdOk.sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.TdOk.sub

/-- info: 'SvelteRender.Link.Cl.frame' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.Cl.frame

/-- info: 'SvelteRender.Link.TdOk.frame' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.TdOk.frame

/-- info: 'SvelteRender.Link.deadE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.deadE

/-- info: 'SvelteRender.Link.deadL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.deadL

/-- info: 'SvelteRender.Link.gone_tailD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.gone_tailD

/-- info: 'SvelteRender.Link.goneD_deadE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.goneD_deadE

/-- info: 'SvelteRender.Link.destroyED' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.destroyED

/-- info: 'SvelteRender.Link.destroyLD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.destroyLD

/-- info: 'SvelteRender.Link.destroyBrD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.destroyBrD

/-- info: 'SvelteRender.Link.cl_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.cl_reach

/-- info: 'SvelteRender.Link.tdok_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.tdok_reach

/-- info: 'SvelteRender.Link.node_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.node_le

/-- info: 'SvelteRender.Link.destroyD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.destroyD

/-- info: 'SvelteRender.Link.machine_destroy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_destroy

/-- info: 'SvelteRender.Link.pend_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.pend_perm

/-- info: 'SvelteRender.Link.machine_destroys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_destroys

/-- info: 'SvelteRender.Link.pend_mounted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.pend_mounted

/-- info: 'SvelteRender.Link.pend_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.pend_dead

/-- info: 'SvelteRender.Link.machine_lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.machine_lifetime

/-- info: 'SvelteRender.Link.attrStep_styleDirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.attrStep_styleDirs

/-- info: 'SvelteRender.Link.dirNames_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.dirNames_cons

/-- info: 'SvelteRender.Link.foldlM_styleDirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.foldlM_styleDirs

/-- info: 'SvelteRender.Link.styleState_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.styleState_cons

/-- info: 'SvelteRender.Link.ite_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.ite_some

/-- info: 'SvelteRender.Link.ite_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Link.ite_mem

/-- info: 'SvelteRender.Link.mem_dirS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.mem_dirS

/-- info: 'SvelteRender.Link.styleState_reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.styleState_reserved

/-- info: 'SvelteRender.Link.styleState_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Link.styleState_set
