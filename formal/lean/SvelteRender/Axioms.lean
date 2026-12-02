/-
  Annex D.6 (SvelteRender): axiom audit. Each `#guard_msgs` fails the build if a theorem of the
  library depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. Every theorem of the library is listed here
  (sec-annex-d-lean-checking).
-/
import SvelteRender.Theorems
import SvelteRender.UpdateProofs
import SvelteRender.Identity
import SvelteRender.WFProofs
import SvelteRender.Fresh

/-- info: 'SvelteRender.E.bind_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.E.bind_ok

/-- info: 'SvelteRender.E.pure_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.E.pure_ok

/-- info: 'SvelteRender.mapR_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.mapR_length

/-- info: 'SvelteRender.mapR_getElem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.mapR_getElem

/-- info: 'SvelteRender.indexed_getElem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.indexed_getElem

/-- info: 'SvelteRender.lookupKey_wfs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.lookupKey_wfs

/-- info: 'SvelteRender.uList_ownIds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.uList_ownIds

/-- info: 'SvelteRender.uNode_ownIds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.uNode_ownIds

/-- info: 'SvelteRender.each_keyed_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.each_keyed_reuse

/-- info: 'SvelteRender.if_same_branch_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.if_same_branch_keeps

/-- info: 'SvelteRender.key_same_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.key_same_keeps

/-- info: 'SvelteRender.E.map_pure' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.E.map_pure

/-- info: 'SvelteRender.E.map_bind_same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.E.map_bind_same

/-- info: 'SvelteRender.E.map_bind_rel' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.E.map_bind_rel

/-- info: 'SvelteRender.E.map_bind_pure' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.E.map_bind_pure

/-- info: 'SvelteRender.E.map_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.E.map_id

/-- info: 'SvelteRender.E.map_bind_rel2' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.E.map_bind_rel2

/-- info: 'SvelteRender.E.map_bind_pure'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.E.map_bind_pure'

/-- info: 'SvelteRender.E.map_error_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.E.map_error_iff

/-- info: 'SvelteRender.E.map_ok_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.E.map_ok_iff

/-- info: 'SvelteRender.viewL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.viewL_append

/-- info: 'SvelteRender.viewL_eq_flatten' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.viewL_eq_flatten

/-- info: 'SvelteRender.mapR_indexed_view' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.mapR_indexed_view

/-- info: 'SvelteRender.mList_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mList_view

/-- info: 'SvelteRender.mNode_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mNode_view

/-- info: 'SvelteRender.mount_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mount_view

/-- info: 'SvelteRender.lookupKey_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.lookupKey_wf

/-- info: 'SvelteRender.itemAt_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.itemAt_wf

/-- info: 'SvelteRender.reuse_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.reuse_wf

/-- info: 'SvelteRender.uList_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.uList_view

/-- info: 'SvelteRender.uNode_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.uNode_view

/-- info: 'SvelteRender.update_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.update_view

/-- info: 'SvelteRender.mapR_items_wf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.mapR_items_wf

/-- info: 'SvelteRender.mList_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mList_wf

/-- info: 'SvelteRender.mNode_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mNode_wf

/-- info: 'SvelteRender.mount_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mount_wf

/-- info: 'SvelteRender.itemAt_wfs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.itemAt_wfs

/-- info: 'SvelteRender.reuse_wfs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.reuse_wfs

/-- info: 'SvelteRender.uList_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.uList_wf

/-- info: 'SvelteRender.uNode_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.uNode_wf

/-- info: 'SvelteRender.update_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.update_wf

/-- info: 'SvelteRender.update_after_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.update_after_mount

/-- info: 'SvelteRender.mem_idsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mem_idsL

/-- info: 'SvelteRender.newIds_idsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.newIds_idsL

/-- info: 'SvelteRender.freshOr_idsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.freshOr_idsL

/-- info: 'SvelteRender.freshOr_of_new' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.freshOr_of_new

/-- info: 'SvelteRender.freshOr_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.freshOr_mono

/-- info: 'SvelteRender.mapR_forall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mapR_forall

/-- info: 'SvelteRender.lookupKey_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.lookupKey_sub

/-- info: 'SvelteRender.itemAt_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.itemAt_sub

/-- info: 'SvelteRender.reuse_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.reuse_sub

/-- info: 'SvelteRender.mList_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mList_gen

/-- info: 'SvelteRender.mNode_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mNode_gen

/-- info: 'SvelteRender.mount_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mount_gen

/-- info: 'SvelteRender.uList_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.uList_gen

/-- info: 'SvelteRender.uNode_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.uNode_gen

/-- info: 'SvelteRender.key_change_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.key_change_new

/-- info: 'SvelteRender.if_switch_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.if_switch_new

/-- info: 'SvelteRender.each_keyed_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.each_keyed_new

/-- info: 'SvelteRender.dyn_change_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.dyn_change_new

/-- info: 'SvelteRender.html_same_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.html_same_keeps

/-- info: 'SvelteRender.html_change_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.html_change_new

/-- info: 'SvelteRender.update_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.update_gen

/-- info: 'SvelteRender.reach_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.reach_wf

/-- info: 'SvelteRender.reach_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.reach_gen

/-- info: 'SvelteRender.reach_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.reach_fresh

/-- info: 'SvelteRender.reach_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.reach_view
