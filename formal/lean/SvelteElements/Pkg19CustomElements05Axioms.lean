/-
  Annex D.12 (SvelteElements), package "19-custom-elements-05": axiom audit of the files
  `SvelteElements/Pkg19CustomElements05*.lean`. Each `#guard_msgs` fails the build if a theorem
  depends on anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg19CustomElements05Exports
import SvelteElements.Pkg19CustomElements05Events
import SvelteElements.Pkg19CustomElements05Examples

/-- info: 'SvelteElements.Pkg19CustomElements05.ok_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.ok_inj

/-- info: 'SvelteElements.Pkg19CustomElements05.verOf_set' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.verOf_set

/-- info: 'SvelteElements.Pkg19CustomElements05.verOf_bump' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.verOf_bump

/-- info: 'SvelteElements.Pkg19CustomElements05.Adv.of_cache' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.Adv.of_cache

/-- info: 'SvelteElements.Pkg19CustomElements05.adv_evalProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.adv_evalProp

/-- info: 'SvelteElements.Pkg19CustomElements05.adv_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.adv_assign

/-- info: 'SvelteElements.Pkg19CustomElements05.dep_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.dep_declared

/-- info: 'SvelteElements.Pkg19CustomElements05.EffOk.adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.EffOk.adv

/-- info: 'SvelteElements.Pkg19CustomElements05.EInv.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.EInv.base

/-- info: 'SvelteElements.Pkg19CustomElements05.EInv.of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.EInv.of

/-- info: 'SvelteElements.Pkg19CustomElements05.EInv.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.EInv.new

/-- info: 'SvelteElements.Pkg19CustomElements05.mem_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.mem_order

/-- info: 'SvelteElements.Pkg19CustomElements05.order_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.order_nodup

/-- info: 'SvelteElements.Pkg19CustomElements05.getAttr_map_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.getAttr_map_mem

/-- info: 'SvelteElements.Pkg19CustomElements05.lastRun_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.lastRun_runs

/-- info: 'SvelteElements.Pkg19CustomElements05.runOf_saw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.runOf_saw

/-- info: 'SvelteElements.Pkg19CustomElements05.runs_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.runs_eff

/-- info: 'SvelteElements.Pkg19CustomElements05.flushE_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.flushE_spec

/-- info: 'SvelteElements.Pkg19CustomElements05.Pre.queue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.Pre.queue

/-- info: 'SvelteElements.Pkg19CustomElements05.flushSyncE_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.flushSyncE_spec

/-- info: 'SvelteElements.Pkg19CustomElements05.writeB_cache' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.writeB_cache

/-- info: 'SvelteElements.Pkg19CustomElements05.writeRef_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.writeRef_pre

/-- info: 'SvelteElements.Pkg19CustomElements05.accessE_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.accessE_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.recordE_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.recordE_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.assignE_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.assignE_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.readE_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.readE_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.setExportE_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.setExportE_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.setObj_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.setObj_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.fold_set_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.fold_set_ne

/-- info: 'SvelteElements.Pkg19CustomElements05.fold_set_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.fold_set_mem

/-- info: 'SvelteElements.Pkg19CustomElements05.proto_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.proto_prop

/-- info: 'SvelteElements.Pkg19CustomElements05.proto_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.proto_export

/-- info: 'SvelteElements.Pkg19CustomElements05.proto_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.proto_none

/-- info: 'SvelteElements.Pkg19CustomElements05.Pre.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.Pre.data

/-- info: 'SvelteElements.Pkg19CustomElements05.hostSet_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.hostSet_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.elemSet_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.elemSet_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.changeAttr_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.changeAttr_frame

/-- info: 'SvelteElements.Pkg19CustomElements05.born_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.born_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.microE_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.microE_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.stepE_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.stepE_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.runE_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.runE_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.mountE_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.mountE_spec

/-- info: 'SvelteElements.Pkg19CustomElements05.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.reach_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.instGet_withFallbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.instGet_withFallbacks

/-- info: 'SvelteElements.Pkg19CustomElements05.changeFallbacks_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.changeFallbacks_spec

/-- info: 'SvelteElements.Pkg19CustomElements05.valOf_changeFallbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.valOf_changeFallbacks

/-- info: 'SvelteElements.Pkg19CustomElements05.changeFallbacks_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.changeFallbacks_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.reachF_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.reachF_inv

/-- info: 'SvelteElements.Pkg19CustomElements05.defMember_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.defMember_ne

/-- info: 'SvelteElements.Pkg19CustomElements05.props_members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.props_members

/-- info: 'SvelteElements.Pkg19CustomElements05.export_members' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.export_members

/-- info: 'SvelteElements.Pkg19CustomElements05.returned_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.returned_prop

/-- info: 'SvelteElements.Pkg19CustomElements05.returned_ordinary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.returned_ordinary

/-- info: 'SvelteElements.Pkg19CustomElements05.returned_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.returned_export

/-- info: 'SvelteElements.Pkg19CustomElements05.getObj_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.getObj_prop

/-- info: 'SvelteElements.Pkg19CustomElements05.setObj_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.setObj_prop

/-- info: 'SvelteElements.Pkg19CustomElements05.cur_writeB_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.cur_writeB_ne

/-- info: 'SvelteElements.Pkg19CustomElements05.lastRun_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.lastRun_append

/-- info: 'SvelteElements.Pkg19CustomElements05.access_synced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.access_synced

/-- info: 'SvelteElements.Pkg19CustomElements05.accessors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.accessors

/-- info: 'SvelteElements.Pkg19CustomElements05.accessors_custom_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.accessors_custom_only

/-- info: 'SvelteElements.Pkg19CustomElements05.mount_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.mount_get

/-- info: 'SvelteElements.Pkg19CustomElements05.accessor_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.accessor_parent

/-- info: 'SvelteElements.Pkg19CustomElements05.accessor_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.accessor_sync

/-- info: 'SvelteElements.Pkg19CustomElements05.accessor_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.accessor_ok

/-- info: 'SvelteElements.Pkg19CustomElements05.reads_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.reads_undefined

/-- info: 'SvelteElements.Pkg19CustomElements05.accessor_fallback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.accessor_fallback

/-- info: 'SvelteElements.Pkg19CustomElements05.accessor_legacy_undefined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.accessor_legacy_undefined

/-- info: 'SvelteElements.Pkg19CustomElements05.elemGet_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.elemGet_prop

/-- info: 'SvelteElements.Pkg19CustomElements05.elemSet_accessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.elemSet_accessor

/-- info: 'SvelteElements.Pkg19CustomElements05.set_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.set_sync

/-- info: 'SvelteElements.Pkg19CustomElements05.getAttr_mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.getAttr_mem

/-- info: 'SvelteElements.Pkg19CustomElements05.IsExport.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.IsExport.mem

/-- info: 'SvelteElements.Pkg19CustomElements05.IsExport.own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.IsExport.own

/-- info: 'SvelteElements.Pkg19CustomElements05.elemGet_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.elemGet_export

/-- info: 'SvelteElements.Pkg19CustomElements05.Keeps.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.Keeps.refl

/-- info: 'SvelteElements.Pkg19CustomElements05.keeps_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.keeps_access

/-- info: 'SvelteElements.Pkg19CustomElements05.keeps_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.keeps_assign

/-- info: 'SvelteElements.Pkg19CustomElements05.keeps_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.keeps_record

/-- info: 'SvelteElements.Pkg19CustomElements05.keeps_export' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.keeps_export

/-- info: 'SvelteElements.Pkg19CustomElements05.keeps_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.keeps_obj

/-- info: 'SvelteElements.Pkg19CustomElements05.keeps_frame' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.keeps_frame

/-- info: 'SvelteElements.Pkg19CustomElements05.keeps_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.keeps_step

/-- info: 'SvelteElements.Pkg19CustomElements05.keeps_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.keeps_run

/-- info: 'SvelteElements.Pkg19CustomElements05.export_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.export_none

/-- info: 'SvelteElements.Pkg19CustomElements05.export_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.export_current

/-- info: 'SvelteElements.Pkg19CustomElements05.export_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.export_kept

/-- info: 'SvelteElements.Pkg19CustomElements05.export_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.export_prop

/-- info: 'SvelteElements.Pkg19CustomElements05.initExports_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.initExports_get

/-- info: 'SvelteElements.Pkg19CustomElements05.export_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.export_initial

/-- info: 'SvelteElements.Pkg19CustomElements05.export_getter_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.export_getter_only

/-- info: 'SvelteElements.Pkg19CustomElements05.mem_erase_ne'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.mem_erase_ne'

/-- info: 'SvelteElements.Pkg19CustomElements05.held_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.held_op

/-- info: 'SvelteElements.Pkg19CustomElements05.held_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.held_run

/-- info: 'SvelteElements.Pkg19CustomElements05.runDoc_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.runDoc_append

/-- info: 'SvelteElements.Pkg19CustomElements05.dispatcher_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.dispatcher_calls

/-- info: 'SvelteElements.Pkg19CustomElements05.dispatcher_no_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.dispatcher_no_instance

/-- info: 'SvelteElements.Pkg19CustomElements05.added_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.added_run

/-- info: 'SvelteElements.Pkg19CustomElements05.dispatcher_not_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.dispatcher_not_dom

/-- info: 'SvelteElements.Pkg19CustomElements05.runDoc_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.runDoc_host

/-- info: 'SvelteElements.Pkg19CustomElements05.dispatcher_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.dispatcher_once

/-- info: 'SvelteElements.Pkg19CustomElements05.dom_event_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.dom_event_reaches

/-- info: 'SvelteElements.Pkg19CustomElements05.Examples.undefLaws_toy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.Examples.undefLaws_toy

/-- info: 'SvelteElements.Pkg19CustomElements05.Examples.reach_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.Examples.reach_host

/-- info: 'SvelteElements.Pkg19CustomElements05.Examples.reach_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements05.Examples.reach_mount
