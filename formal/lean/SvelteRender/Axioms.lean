/-
  Annex D.6 (SvelteRender): axiom audit. Each `#guard_msgs` fails the build if a theorem of the
  library depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. Every theorem of the library is listed here
  (sec-annex-d-lean-checking).
-/
import SvelteRender.Theorems
import SvelteRender.Restrict
import SvelteRender.UpdateProofs
import SvelteRender.Identity
import SvelteRender.WFProofs
import SvelteRender.Fresh
import SvelteRender.Blocks
import SvelteRender.Events
import SvelteRender.Transitions
import SvelteRender.Reactive
import SvelteRender.ReactiveExamples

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

/-- info: 'SvelteRender.mapM_except_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mapM_except_length

/-- info: 'SvelteRender.indexed_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.indexed_length

/-- info: 'SvelteRender.itemAt_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.itemAt_some

/-- info: 'SvelteRender.itemAt_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.itemAt_none

/-- info: 'SvelteRender.each_update_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.each_update_items

/-- info: 'SvelteRender.each_unkeyed_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.each_unkeyed_length

/-- info: 'SvelteRender.each_unkeyed_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.each_unkeyed_reuse

/-- info: 'SvelteRender.each_unkeyed_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.each_unkeyed_new

/-- info: 'SvelteRender.await_same_state_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.await_same_state_keeps

/-- info: 'SvelteRender.await_switch_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.await_switch_new

/-- info: 'SvelteRender.boundary_failed_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.boundary_failed_stays

/-- info: 'SvelteRender.boundary_catch_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.boundary_catch_new

/-- info: 'SvelteRender.boundary_failed_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.boundary_failed_view

/-- info: 'SvelteRender.dispatch_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.dispatch_prefix

/-- info: 'SvelteRender.dispatch_target_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.dispatch_target_first

/-- info: 'SvelteRender.dispatch_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.dispatch_all

/-- info: 'SvelteRender.dispatch_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.dispatch_append

/-- info: 'SvelteRender.dispatch_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.dispatch_stop

/-- info: 'SvelteRender.dispatch_eventPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.dispatch_eventPath

/-- info: 'SvelteRender.eventPath_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.eventPath_update

/-- info: 'SvelteRender.observe_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.observe_final

/-- info: 'SvelteRender.outro_wait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.outro_wait

/-- info: 'SvelteRender.intro_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.intro_running

/-- info: 'SvelteRender.outro_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.outro_final

/-- info: 'SvelteRender.intro_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.intro_final

/-- info: 'SvelteRender.no_transitions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.no_transitions

/-- info: 'SvelteRender.transitions_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.transitions_final

/-- info: 'SvelteRender.Rd.pre_toEff' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Rd.pre_toEff

/-- info: 'SvelteRender.Rd.reachesWrite_toEff' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Rd.reachesWrite_toEff

/-- info: 'SvelteRender.Rd.noWrite_toEff' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Rd.noWrite_toEff

/-- info: 'SvelteRender.Rd.eval_congr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Rd.eval_congr

/-- info: 'SvelteRender.served_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.served_parts

/-- info: 'SvelteRender.effect_output_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.effect_output_current

/-- info: 'SvelteRender.effCtx_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.effCtx_after_flush

/-- info: 'SvelteRender.dom_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.dom_after_flush

/-- info: 'SvelteRender.mount_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mount_after_flush

/-- info: 'SvelteRender.reachable_writes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.reachable_writes

/-- info: 'SvelteRender.set_src_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.set_src_val

/-- info: 'SvelteRender.set_src_val_std' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.set_src_val_std

/-- info: 'SvelteRender.event_then_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.event_then_flush

/-- info: 'SvelteRender.bind_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.bind_roundtrip

/-- info: 'SvelteRender.ReactiveExamples.acyclic' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.ReactiveExamples.acyclic

/-- info: 'SvelteRender.ReactiveExamples.std' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.ReactiveExamples.std

/-- info: 'SvelteRender.ReactiveExamples.realizes' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.ReactiveExamples.realizes

/-- info: 'SvelteRender.ReactiveExamples.noWrite' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.ReactiveExamples.noWrite

/-- info: 'SvelteRender.ReactiveExamples.flush_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.ReactiveExamples.flush_completes

/-- info: 'SvelteRender.ReactiveExamples.mount_flush_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.ReactiveExamples.mount_flush_completes

/-- info: 'SvelteRender.ReactiveExamples.example_dom_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.ReactiveExamples.example_dom_after_flush

/-- info: 'SvelteRender.Ext.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Ext.refl

/-- info: 'SvelteRender.Ext.of_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Ext.of_eq

/-- info: 'SvelteRender.Ext.bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Ext.bind

/-- info: 'SvelteRender.Ext.bind_same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Ext.bind_same

/-- info: 'SvelteRender.Ext.ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Ext.ok

/-- info: 'SvelteRender.Ext.mapR' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Ext.mapR

/-- info: 'SvelteRender.Ext.mapM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Ext.mapM

/-- info: 'SvelteRender.Ext.foldlM' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Ext.foldlM

/-- info: 'SvelteRender.textRun_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.textRun_ext

/-- info: 'SvelteRender.attrValue_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.attrValue_ext

/-- info: 'SvelteRender.attrString_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.attrString_ext

/-- info: 'SvelteRender.classBase_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.classBase_ext

/-- info: 'SvelteRender.styleBase_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.styleBase_ext

/-- info: 'SvelteRender.attrStep_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.attrStep_ext

/-- info: 'SvelteRender.attrsOf_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.attrsOf_ext

/-- info: 'SvelteRender.constBinds_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.constBinds_ext

/-- info: 'SvelteRender.fragScope_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.fragScope_ext

/-- info: 'SvelteRender.itemScope_ext' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.itemScope_ext

/-- info: 'SvelteRender.eachKeys_ext' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.eachKeys_ext

/-- info: 'SvelteRender.propScope_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.propScope_ext

/-- info: 'SvelteRender.rList_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.rList_ext

/-- info: 'SvelteRender.rNode_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.rNode_ext

/-- info: 'SvelteRender.render_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.render_restrict

/-- info: 'SvelteRender.render_restrict_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.render_restrict_ok

/-- info: 'SvelteRender.mapM_except_getElem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mapM_except_getElem

/-- info: 'SvelteRender.specialsL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.specialsL_append

/-- info: 'SvelteRender.specials_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.specials_view

/-- info: 'SvelteRender.specialsL_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.specialsL_view

/-- info: 'SvelteRender.targetDataI_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.targetDataI_perm

/-- info: 'SvelteRender.stateCtx_ext' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.stateCtx_ext

/-- info: 'SvelteRender.dom_after_flush_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.dom_after_flush_current

/-- info: 'SvelteRender.ReactiveExamples.acyclic2' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.ReactiveExamples.acyclic2

/-- info: 'SvelteRender.ReactiveExamples.std2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.ReactiveExamples.std2

/-- info: 'SvelteRender.ReactiveExamples.realizes2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.ReactiveExamples.realizes2

/-- info: 'SvelteRender.ReactiveExamples.noWrite2' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.ReactiveExamples.noWrite2

/-- info: 'SvelteRender.ReactiveExamples.flush_completes2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.ReactiveExamples.flush_completes2

/-- info: 'SvelteRender.ReactiveExamples.example_block_dom_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.ReactiveExamples.example_block_dom_after_flush
