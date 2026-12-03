/-
  Annex D.12 (SvelteElements): axiom audit of `SvelteElements/RendererMount.lean`
  (sec-annex-d-elements-rmount): the tree that a derived mount program builds on the reference
  store, compared with the client model, and the update of kept nodes as a program. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of the
  file is listed here (sec-annex-d-lean-checking).
-/
import SvelteElements.RendererMount

/-- info: 'SvelteElements.Ext.mapM_congr'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.mapM_congr'

/-- info: 'SvelteElements.Ext.view_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.view_frame

/-- info: 'SvelteElements.Ext.viewIs_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.viewIs_frame

/-- info: 'SvelteElements.Ext.mapM_viewIs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.mapM_viewIs

/-- info: 'SvelteElements.Ext.rep_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.rep_add

/-- info: 'SvelteElements.Ext.hasType_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.hasType_of

/-- info: 'SvelteElements.Ext.insertX_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.insertX_new

/-- info: 'SvelteElements.Ext.attrsProg_ref' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.attrsProg_ref

/-- info: 'SvelteElements.Ext.evsProg_ref' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.evsProg_ref

/-- info: 'SvelteElements.Ext.mountNode_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.mountNode_ref

/-- info: 'SvelteElements.Ext.mountList_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.mountList_ref

/-- info: 'SvelteElements.Ext.aTL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.aTL_append

/-- info: 'SvelteElements.Ext.aOfTreeL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.aOfTreeL_append

/-- info: 'SvelteElements.Ext.aT_tOfInst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.aT_tOfInst

/-- info: 'SvelteElements.Ext.aT_tOfInstL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.aT_tOfInstL

/-- info: 'SvelteElements.Ext.setAttr_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.setAttr_fresh

/-- info: 'SvelteElements.Ext.setAll_aux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.setAll_aux

/-- info: 'SvelteElements.Ext.setAll_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.setAll_nodup

/-- info: 'SvelteElements.Ext.mount_store_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.mount_store_render

/-- info: 'SvelteElements.Ext.lays_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.lays_frame

/-- info: 'SvelteElements.Ext.laysL_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.laysL_frame

/-- info: 'SvelteElements.Ext.getAttr_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.getAttr_append

/-- info: 'SvelteElements.Ext.getAttr_foldl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.getAttr_foldl

/-- info: 'SvelteElements.Ext.getAttr_setAll' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Ext.getAttr_setAll

/-- info: 'SvelteElements.Ext.getAttr_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.getAttr_none_iff

/-- info: 'SvelteElements.Ext.getAttr_isNone_reverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.getAttr_isNone_reverse

/-- info: 'SvelteElements.Ext.attrPatch_ref'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.attrPatch_ref'

/-- info: 'SvelteElements.Ext.sameT_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.sameT_size

/-- info: 'SvelteElements.Ext.sameL_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.sameL_size

/-- info: 'SvelteElements.Ext.sameL_tops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.sameL_tops

/-- info: 'SvelteElements.Ext.lays_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.lays_view

/-- info: 'SvelteElements.Ext.laysL_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.laysL_view

/-- info: 'SvelteElements.Ext.updT_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.updT_ref

/-- info: 'SvelteElements.Ext.updTL_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.updTL_ref

/-- info: 'SvelteElements.Ext.mount_update_store_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Ext.mount_update_store_render
