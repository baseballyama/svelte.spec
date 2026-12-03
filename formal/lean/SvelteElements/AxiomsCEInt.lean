/-
  Annex D.12 (SvelteElements): axiom audit of the files `SvelteElements/CEInt*.lean` (area
  "ce-int": hosts across re-creations, several hosts in a document with their style elements,
  DOM events through nested hosts with stop flags, `extend` and closed shadow roots over whole
  programs). Each `#guard_msgs` fails the build if a theorem depends on anything beyond the
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every
  theorem of these files is listed here (sec-annex-d-lean-checking, sec-annex-d-elements-ce-int).
-/

import SvelteElements.CEIntHost
import SvelteElements.CEIntDoc
import SvelteElements.CEIntDispatch
import SvelteElements.CEIntExtend

/-- info: 'SvelteElements.CE.CEInt.xrunT_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.xrunT_ind

/-- info: 'SvelteElements.CE.CEInt.slotsRecord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.slotsRecord_eq

/-- info: 'SvelteElements.CE.CEInt.recFold_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.recFold_gen

/-- info: 'SvelteElements.CE.CEInt.mem_keys_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.mem_keys_iff

/-- info: 'SvelteElements.CE.CEInt.mem_existing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.mem_existing

/-- info: 'SvelteElements.CE.CEInt.mem_slotNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.mem_slotNames

/-- info: 'SvelteElements.CE.CEInt.dataChildren_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dataChildren_eq

/-- info: 'SvelteElements.CE.CEInt.xpost_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.xpost_keys

/-- info: 'SvelteElements.CE.CEInt.split_snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.split_snoc

/-- info: 'SvelteElements.CE.CEInt.firstCA_snoc' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.firstCA_snoc

/-- info: 'SvelteElements.CE.CEInt.slotsOK_snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.slotsOK_snoc

/-- info: 'SvelteElements.CE.CEInt.KDef_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.KDef_snoc

/-- info: 'SvelteElements.CE.CEInt.cinv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.cinv_step

/-- info: 'SvelteElements.CE.CEInt.xcre_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.xcre_inv

/-- info: 'SvelteElements.CE.CEInt.x_slots_recreate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.x_slots_recreate

/-- info: 'SvelteElements.CE.CEInt.traceOK_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.traceOK_append

/-- info: 'SvelteElements.CE.CEInt.pendOf_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.pendOf_append

/-- info: 'SvelteElements.CE.CEInt.xtrace_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.xtrace_inv

/-- info: 'SvelteElements.CE.CEInt.x_regs_recreate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.x_regs_recreate

/-- info: 'SvelteElements.CE.CEInt.pendStep_fold_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.pendStep_fold_sub

/-- info: 'SvelteElements.CE.CEInt.x_listener_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.x_listener_lost

/-- info: 'SvelteElements.CE.CEInt.xpost_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.xpost_shape

/-- info: 'SvelteElements.CE.CEInt.firsts_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.firsts_append

/-- info: 'SvelteElements.CE.CEInt.mem_firsts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.mem_firsts

/-- info: 'SvelteElements.CE.CEInt.firsts_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.firsts_nodup

/-- info: 'SvelteElements.CE.CEInt.firsts_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.firsts_one

/-- info: 'SvelteElements.CE.CEInt.filterMap_map_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.filterMap_map_pair

/-- info: 'SvelteElements.CE.CEInt.styleSeq_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.styleSeq_append

/-- info: 'SvelteElements.CE.CEInt.effSeq_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.effSeq_append

/-- info: 'SvelteElements.CE.CEInt.inv_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.inv_entries

/-- info: 'SvelteElements.CE.CEInt.dstep1_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dstep1_inv

/-- info: 'SvelteElements.CE.CEInt.dinv_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dinv_placed

/-- info: 'SvelteElements.CE.CEInt.dfold_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dfold_inv

/-- info: 'SvelteElements.CE.CEInt.dstep_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dstep_inv

/-- info: 'SvelteElements.CE.CEInt.drun_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.drun_inv

/-- info: 'SvelteElements.CE.CEInt.dinv_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dinv_new

/-- info: 'SvelteElements.CE.CEInt.doc_style_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.doc_style_order

/-- info: 'SvelteElements.CE.CEInt.doc_style_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.doc_style_once

/-- info: 'SvelteElements.CE.CEInt.split_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.split_mid

/-- info: 'SvelteElements.CE.CEInt.binv_entries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.binv_entries

/-- info: 'SvelteElements.CE.CEInt.dstep1_binv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dstep1_binv

/-- info: 'SvelteElements.CE.CEInt.dfold_binv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dfold_binv

/-- info: 'SvelteElements.CE.CEInt.drun_binv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.drun_binv

/-- info: 'SvelteElements.CE.CEInt.doc_style_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.doc_style_before

/-- info: 'SvelteElements.CE.CEInt.invokeS_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.invokeS_none

/-- info: 'SvelteElements.CE.CEInt.dispatchS_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dispatchS_none

/-- info: 'SvelteElements.CE.CEInt.invokeS_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.invokeS_prefix

/-- info: 'SvelteElements.CE.CEInt.invokeS_full' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.invokeS_full

/-- info: 'SvelteElements.CE.CEInt.dispatchS_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dispatchS_prefix

/-- info: 'SvelteElements.CE.CEInt.invokeS_imm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.invokeS_imm

/-- info: 'SvelteElements.CE.CEInt.invokeS_stop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.invokeS_stop

/-- info: 'SvelteElements.CE.CEInt.invokeS_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.invokeS_node

/-- info: 'SvelteElements.CE.CEInt.dispatchS_imm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dispatchS_imm

/-- info: 'SvelteElements.CE.CEInt.dispatchS_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dispatchS_stop

/-- info: 'SvelteElements.CE.CEInt.dispatchS_none_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dispatchS_none_eq

/-- info: 'SvelteElements.CE.CEInt.treeUp_nohost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.treeUp_nohost

/-- info: 'SvelteElements.CE.CEInt.outPath_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.outPath_host

/-- info: 'SvelteElements.CE.CEInt.outPath_nohost_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.outPath_nohost_none

/-- info: 'SvelteElements.CE.CEInt.callsAt_fullS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.callsAt_fullS

/-- info: 'SvelteElements.CE.CEInt.nested_host_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.nested_host_called

/-- info: 'SvelteElements.CE.CEInt.mem_fullS_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.mem_fullS_node

/-- info: 'SvelteElements.CE.CEInt.nested_not_composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.nested_not_composed

/-- info: 'SvelteElements.CE.CEInt.xactiveDom_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.xactiveDom_cons

/-- info: 'SvelteElements.CE.CEInt.dstep1_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dstep1_dom

/-- info: 'SvelteElements.CE.CEInt.dfold_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dfold_dom

/-- info: 'SvelteElements.CE.CEInt.dstep_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.dstep_dom

/-- info: 'SvelteElements.CE.CEInt.drun_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.drun_dom

/-- info: 'SvelteElements.CE.CEInt.doc_dom_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.doc_dom_host

/-- info: 'SvelteElements.CE.CEInt.ownSub_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.ownSub_eq

/-- info: 'SvelteElements.CE.CEInt.ownSub_trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.ownSub_trans

/-- info: 'SvelteElements.CE.CEInt.schedule_own' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.schedule_own

/-- info: 'SvelteElements.CE.CEInt.writeProp_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.writeProp_own

/-- info: 'SvelteElements.CE.CEInt.attributeChanged_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.attributeChanged_own

/-- info: 'SvelteElements.CE.CEInt.flush_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.flush_own

/-- info: 'SvelteElements.CE.CEInt.flushSync_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.flushSync_own

/-- info: 'SvelteElements.CE.CEInt.adopt_ownSub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.adopt_ownSub

/-- info: 'SvelteElements.CE.CEInt.createU_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.createU_own

/-- info: 'SvelteElements.CE.CEInt.hstep_ownSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.hstep_ownSub

/-- info: 'SvelteElements.CE.CEInt.setProp_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.setProp_own

/-- info: 'SvelteElements.CE.CEInt.lookup_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.lookup_free

/-- info: 'SvelteElements.CE.CEInt.setE_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.setE_free

/-- info: 'SvelteElements.CE.CEInt.setE_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.setE_none

/-- info: 'SvelteElements.CE.CEInt.estep_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.estep_free

/-- info: 'SvelteElements.CE.CEInt.extend_conservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.extend_conservative

/-- info: 'SvelteElements.CE.CEInt.erun_none_hrun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.erun_none_hrun

/-- info: 'SvelteElements.CE.CEInt.finalOf_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.finalOf_cons

/-- info: 'SvelteElements.CE.CEInt.setE_noOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.setE_noOwn

/-- info: 'SvelteElements.CE.CEInt.setStep_noOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.setStep_noOwn

/-- info: 'SvelteElements.CE.CEInt.extend_override' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.extend_override

/-- info: 'SvelteElements.CE.CEInt.extend_member_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.extend_member_reach

/-- info: 'SvelteElements.CE.CEInt.xrunT_shadow_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.xrunT_shadow_const

/-- info: 'SvelteElements.CE.CEInt.closed_unobservable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.CEInt.closed_unobservable
