/-
  Annex D.12 (SvelteElements): axiom audit of the extension of the renderer model
  (`SvelteElements/RendererExt*.lean`, sec-annex-d-elements-rext). Each `#guard_msgs` fails the
  build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of these files is listed
  here (sec-annex-d-lean-checking). The expected messages are filled in by the build.
-/
import SvelteElements.RendererExtTemplates
import SvelteElements.RendererExtHydrate
import SvelteElements.RendererExtStore
import SvelteElements.RendererExtBoundary

/-- info: 'SvelteElements.Ext.lrel_snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.lrel_snoc

/-- info: 'SvelteElements.Ext.lrel_reg_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.lrel_reg_mono

/-- info: 'SvelteElements.Ext.regRel_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.regRel_eq

/-- info: 'SvelteElements.Ext.lrel_eraseReg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.lrel_eraseReg

/-- info: 'SvelteElements.Ext.lrel_reg_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.lrel_reg_unique

/-- info: 'SvelteElements.Ext.foldIns_corr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.foldIns_corr

/-- info: 'SvelteElements.Ext.anchor_eq_corr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.anchor_eq_corr

/-- info: 'SvelteElements.Ext.insertX_corr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.insertX_corr

/-- info: 'SvelteElements.Ext.decide_mem_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.decide_mem_corr

/-- info: 'SvelteElements.Ext.okInsertX_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.okInsertX_corr

/-- info: 'SvelteElements.Ext.okConnect_corr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.okConnect_corr

/-- info: 'SvelteElements.Ext.env_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.env_some

/-- info: 'SvelteElements.Ext.optNode_corr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.optNode_corr

/-- info: 'SvelteElements.Ext.anchor_corr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.anchor_corr

/-- info: 'SvelteElements.Ext.x_exec_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.x_exec_corr

/-- info: 'SvelteElements.Ext.regVars_lrel' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.regVars_lrel

/-- info: 'SvelteElements.Ext.x_renderer_independence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.x_renderer_independence

/-- info: 'SvelteElements.Ext.x_same_tree_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.x_same_tree_two

/-- info: 'SvelteElements.Ext.insertX_of_okInsert' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.insertX_of_okInsert

/-- info: 'SvelteElements.Ext.foldIns_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.foldIns_none

/-- info: 'SvelteElements.Ext.insertX_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.insertX_none

/-- info: 'SvelteElements.Ext.domXLawful' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.domXLawful

/-- info: 'SvelteElements.Ext.unmount_listenerCalls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.unmount_listenerCalls

/-- info: 'SvelteElements.Ext.unmount_env_tr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.unmount_env_tr

/-- info: 'SvelteElements.Ext.unmountRef_lis' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.unmountRef_lis

/-- info: 'SvelteElements.Ext.unmount_keeps_listeners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.unmount_keeps_listeners

/-- info: 'SvelteElements.Ext.evsProg_calls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.evsProg_calls

/-- info: 'SvelteElements.Ext.attrsProg_calls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.attrsProg_calls

/-- info: 'SvelteElements.Ext.mount_unmount_calls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.mount_unmount_calls

/-- info: 'SvelteElements.Ext.boundary_catches_connect' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.boundary_catches_connect

/-- info: 'SvelteElements.Ext.Hyd.stripL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Hyd.stripL_append

/-- info: 'SvelteElements.Ext.Hyd.crossL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Hyd.crossL_append

/-- info: 'SvelteElements.Ext.Hyd.hydN_srv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Hyd.hydN_srv

/-- info: 'SvelteElements.Ext.Hyd.hydL_srv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Hyd.hydL_srv

/-- info: 'SvelteElements.Ext.Hyd.findStartH_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.Hyd.findStartH_append

/-- info: 'SvelteElements.Ext.Hyd.hydrate_custom_renderer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.Hyd.hydrate_custom_renderer

/-- info: 'SvelteElements.Ext.upd_at' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.upd_at

/-- info: 'SvelteElements.Ext.upd_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.upd_ne

/-- info: 'SvelteElements.Ext.alloc_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.alloc_ne

/-- info: 'SvelteElements.Ext.hasType_all' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Ext.hasType_all

/-- info: 'SvelteElements.Ext.eraseN_mid' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.eraseN_mid

/-- info: 'SvelteElements.Ext.nextAfter_mid' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.nextAfter_mid

/-- info: 'SvelteElements.Ext.kids_remove' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.kids_remove

/-- info: 'SvelteElements.Ext.kids_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.kids_next

/-- info: 'SvelteElements.Ext.walk_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.walk_spec

/-- info: 'SvelteElements.Ext.insBefore_skip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.insBefore_skip

/-- info: 'SvelteElements.Ext.insBefore_mid' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.insBefore_mid

/-- info: 'SvelteElements.Ext.okInsertX_cross' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.okInsertX_cross

/-- info: 'SvelteElements.Ext.insert_cross' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.insert_cross

/-- info: 'SvelteElements.Ext.kids_alloc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.kids_alloc

/-- info: 'SvelteElements.Ext.crossAt_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.crossAt_step

/-- info: 'SvelteElements.Ext.hydrate_cross_unmount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.hydrate_cross_unmount

/-- info: 'SvelteElements.Ext.anchor_before_root_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.anchor_before_root_stays

/-- info: 'SvelteElements.Ext.srvL_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.srvL_cons

/-- info: 'SvelteElements.Ext.anchN_marker' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.anchN_marker

/-- info: 'SvelteElements.Ext.anchL_marker' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.anchL_marker

/-- info: 'SvelteElements.Ext.anchN_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.anchN_nodup

/-- info: 'SvelteElements.Ext.anchL_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.anchL_nodup

/-- info: 'SvelteElements.Ext.hydrate_root_unmount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.hydrate_root_unmount

/-- info: 'SvelteElements.Ext.teardown_removes_content' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.teardown_removes_content

/-- info: 'SvelteElements.Ext.corr_kids' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.corr_kids

/-- info: 'SvelteElements.Ext.corr_detached' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.corr_detached

/-- info: 'SvelteElements.Ext.hydrate_cross_unmount_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.hydrate_cross_unmount_any

/-- info: 'SvelteElements.Ext.upd_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.upd_keep

/-- info: 'SvelteElements.Ext.detach_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.detach_keep

/-- info: 'SvelteElements.Ext.insert_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.insert_keep

/-- info: 'SvelteElements.Ext.foldl_insert_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.foldl_insert_keep

/-- info: 'SvelteElements.Ext.insertX_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.insertX_keep

/-- info: 'SvelteElements.Ext.alloc_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.alloc_keep

/-- info: 'SvelteElements.Ext.execRefX_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.execRefX_dom

/-- info: 'SvelteElements.Ext.remove_detached' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.remove_detached

/-- info: 'SvelteElements.Ext.removeVars_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.removeVars_spec

/-- info: 'SvelteElements.Ext.svBoundary_failed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.svBoundary_failed

/-- info: 'SvelteElements.Ext.removeVars_done_tr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.removeVars_done_tr

/-- info: 'SvelteElements.Ext.svBoundary_removal_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.svBoundary_removal_any
