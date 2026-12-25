/-
  Annex D.12 (SvelteElements), package "19-custom-elements-04": axiom audit of the files
  `SvelteElements/Pkg19CustomElements04*.lean`. Each `#guard_msgs` fails the build if a theorem
  depends on anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg19CustomElements04Create
import SvelteElements.Pkg19CustomElements04Examples

/-- info: 'SvelteElements.Pkg19CustomElements04.Same.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.Same.trans

/-- info: 'SvelteElements.Pkg19CustomElements04.evalProp_cache_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.evalProp_cache_ne

/-- info: 'SvelteElements.Pkg19CustomElements04.ok_evalProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.ok_evalProp

/-- info: 'SvelteElements.Pkg19CustomElements04.ok_evalAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.ok_evalAll

/-- info: 'SvelteElements.Pkg19CustomElements04.clean_evalProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.clean_evalProp

/-- info: 'SvelteElements.Pkg19CustomElements04.evalAll_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.evalAll_fresh

/-- info: 'SvelteElements.Pkg19CustomElements04.cache_eq_cur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.cache_eq_cur

/-- info: 'SvelteElements.Pkg19CustomElements04.due_of_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.due_of_stale

/-- info: 'SvelteElements.Pkg19CustomElements04.not_due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.not_due

/-- info: 'SvelteElements.Pkg19CustomElements04.flush_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.flush_inst

/-- info: 'SvelteElements.Pkg19CustomElements04.flush_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.flush_attrs

/-- info: 'SvelteElements.Pkg19CustomElements04.writeB_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.writeB_inst

/-- info: 'SvelteElements.Pkg19CustomElements04.ok_writeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.ok_writeB

/-- info: 'SvelteElements.Pkg19CustomElements04.clean_writeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.clean_writeB

/-- info: 'SvelteElements.Pkg19CustomElements04.ok_assignProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.ok_assignProp

/-- info: 'SvelteElements.Pkg19CustomElements04.assign_same_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.assign_same_clean

/-- info: 'SvelteElements.Pkg19CustomElements04.clean_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.clean_new

/-- info: 'SvelteElements.Pkg19CustomElements04.reflects_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.reflects_declared

/-- info: 'SvelteElements.Pkg19CustomElements04.reflectsName_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.reflectsName_of

/-- info: 'SvelteElements.Pkg19CustomElements04.reflectsName_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.reflectsName_declared

/-- info: 'SvelteElements.Pkg19CustomElements04.clean_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.clean_eval

/-- info: 'SvelteElements.Pkg19CustomElements04.clean_evalAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.clean_evalAll

/-- info: 'SvelteElements.Pkg19CustomElements04.reflect_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.reflect_frame

/-- info: 'SvelteElements.Pkg19CustomElements04.flush_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.flush_frame

/-- info: 'SvelteElements.Pkg19CustomElements04.flushP_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.flushP_ok

/-- info: 'SvelteElements.Pkg19CustomElements04.flushSyncP_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.flushSyncP_ok

/-- info: 'SvelteElements.Pkg19CustomElements04.Inv.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.Inv.new

/-- info: 'SvelteElements.Pkg19CustomElements04.Inv.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.Inv.congr

/-- info: 'SvelteElements.Pkg19CustomElements04.inv_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.inv_flush

/-- info: 'SvelteElements.Pkg19CustomElements04.inv_writeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.inv_writeB

/-- info: 'SvelteElements.Pkg19CustomElements04.create_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.create_full

/-- info: 'SvelteElements.Pkg19CustomElements04.create_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.create_noop

/-- info: 'SvelteElements.Pkg19CustomElements04.inv_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.inv_create

/-- info: 'SvelteElements.Pkg19CustomElements04.inv_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.inv_task

/-- info: 'SvelteElements.Pkg19CustomElements04.inv_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.inv_drain

/-- info: 'SvelteElements.Pkg19CustomElements04.inv_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.inv_attr

/-- info: 'SvelteElements.Pkg19CustomElements04.defOf_none_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.defOf_none_ne

/-- info: 'SvelteElements.Pkg19CustomElements04.defOf_some_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.defOf_some_mem

/-- info: 'SvelteElements.Pkg19CustomElements04.ok_writeRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.ok_writeRef

/-- info: 'SvelteElements.Pkg19CustomElements04.setProp_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.setProp_flush

/-- info: 'SvelteElements.Pkg19CustomElements04.inv_setProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.inv_setProp

/-- info: 'SvelteElements.Pkg19CustomElements04.inv_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.inv_assign

/-- info: 'SvelteElements.Pkg19CustomElements04.inv_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.inv_read

/-- info: 'SvelteElements.Pkg19CustomElements04.inv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.inv_step

/-- info: 'SvelteElements.Pkg19CustomElements04.run_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.run_inv

/-- info: 'SvelteElements.Pkg19CustomElements04.run_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.run_sync

/-- info: 'SvelteElements.Pkg19CustomElements04.sync_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.sync_new

/-- info: 'SvelteElements.Pkg19CustomElements04.lastStored_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.lastStored_append

/-- info: 'SvelteElements.Pkg19CustomElements04.stored_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.stored_cons

/-- info: 'SvelteElements.Pkg19CustomElements04.lastStored_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.lastStored_map

/-- info: 'SvelteElements.Pkg19CustomElements04.reflectL_stores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.reflectL_stores

/-- info: 'SvelteElements.Pkg19CustomElements04.stored_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.stored_reflect

/-- info: 'SvelteElements.Pkg19CustomElements04.stored_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.stored_flush

/-- info: 'SvelteElements.Pkg19CustomElements04.stored_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.stored_initial

/-- info: 'SvelteElements.Pkg19CustomElements04.stored_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.stored_task

/-- info: 'SvelteElements.Pkg19CustomElements04.stored_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.stored_drain

/-- info: 'SvelteElements.Pkg19CustomElements04.stored_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.stored_attr

/-- info: 'SvelteElements.Pkg19CustomElements04.flushStores_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.flushStores_congr

/-- info: 'SvelteElements.Pkg19CustomElements04.writeB_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.writeB_congr

/-- info: 'SvelteElements.Pkg19CustomElements04.writeRef_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.writeRef_congr

/-- info: 'SvelteElements.Pkg19CustomElements04.stored_setProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.stored_setProp

/-- info: 'SvelteElements.Pkg19CustomElements04.assign_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.assign_frame

/-- info: 'SvelteElements.Pkg19CustomElements04.stored_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.stored_step

/-- info: 'SvelteElements.Pkg19CustomElements04.run_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.run_stored

/-- info: 'SvelteElements.Pkg19CustomElements04.step_flushes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.step_flushes

/-- info: 'SvelteElements.Pkg19CustomElements04.runQ_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.runQ_append

/-- info: 'SvelteElements.Pkg19CustomElements04.getPropP_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.getPropP_inst

/-- info: 'SvelteElements.Pkg19CustomElements04.defOf_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.defOf_mem

/-- info: 'SvelteElements.Pkg19CustomElements04.toAttr_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.toAttr_iff

/-- info: 'SvelteElements.Pkg19CustomElements04.due_withQueue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.due_withQueue

/-- info: 'SvelteElements.Pkg19CustomElements04.flushes_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.flushes_value

/-- info: 'SvelteElements.Pkg19CustomElements04.effect_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.effect_writes

/-- info: 'SvelteElements.Pkg19CustomElements04.reflect_boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.reflect_boolean

/-- info: 'SvelteElements.Pkg19CustomElements04.reflect_json' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.reflect_json

/-- info: 'SvelteElements.Pkg19CustomElements04.reflect_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.reflect_plain

/-- info: 'SvelteElements.Pkg19CustomElements04.changed_due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.changed_due

/-- info: 'SvelteElements.Pkg19CustomElements04.changed_prop_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.changed_prop_reflected

/-- info: 'SvelteElements.Pkg19CustomElements04.attrs_before_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.attrs_before_flush

/-- info: 'SvelteElements.Pkg19CustomElements04.assign_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.assign_reflected

/-- info: 'SvelteElements.Pkg19CustomElements04.attr_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.attr_inst

/-- info: 'SvelteElements.Pkg19CustomElements04.attr_rewritten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.attr_rewritten

/-- info: 'SvelteElements.Pkg19CustomElements04.attr_is_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.attr_is_observed

/-- info: 'SvelteElements.Pkg19CustomElements04.attr_rewritten_types' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.attr_rewritten_types

/-- info: 'SvelteElements.Pkg19CustomElements04.same_value_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.same_value_kept

/-- info: 'SvelteElements.Pkg19CustomElements04.bound_fallback_rewritten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.bound_fallback_rewritten

/-- info: 'SvelteElements.Pkg19CustomElements04.setProp_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.setProp_reflected

/-- info: 'SvelteElements.Pkg19CustomElements04.prop_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.prop_get

/-- info: 'SvelteElements.Pkg19CustomElements04.assign_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.assign_read

/-- info: 'SvelteElements.Pkg19CustomElements04.initRecord_fallback' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.initRecord_fallback

/-- info: 'SvelteElements.Pkg19CustomElements04.initRecord_undefined' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.initRecord_undefined

/-- info: 'SvelteElements.Pkg19CustomElements04.create_given' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.create_given

/-- info: 'SvelteElements.Pkg19CustomElements04.create_last_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.create_last_stored

/-- info: 'SvelteElements.Pkg19CustomElements04.set_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.set_before

/-- info: 'SvelteElements.Pkg19CustomElements04.set_undeclared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.set_undeclared

/-- info: 'SvelteElements.Pkg19CustomElements04.attr_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.attr_change

/-- info: 'SvelteElements.Pkg19CustomElements04.attr_change_settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.attr_change_settles

/-- info: 'SvelteElements.Pkg19CustomElements04.reflect_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.reflect_initial

/-- info: 'SvelteElements.Pkg19CustomElements04.create_bound_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.create_bound_free

/-- info: 'SvelteElements.Pkg19CustomElements04.created_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.created_flush

/-- info: 'SvelteElements.Pkg19CustomElements04.reconnect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.reconnect

/-- info: 'SvelteElements.Pkg19CustomElements04.assigned_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.assigned_stored

/-- info: 'SvelteElements.Pkg19CustomElements04.create_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.create_any

/-- info: 'SvelteElements.Pkg19CustomElements04.created_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.created_with

/-- info: 'SvelteElements.Pkg19CustomElements04.created_reflects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.created_reflects

/-- info: 'SvelteElements.Pkg19CustomElements04.create_from_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.create_from_stored

/-- info: 'SvelteElements.Pkg19CustomElements04.stored_slot' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.stored_slot

/-- info: 'SvelteElements.Pkg19CustomElements04.slot_frame' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.slot_frame

/-- info: 'SvelteElements.Pkg19CustomElements04.stored_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.stored_own

/-- info: 'SvelteElements.Pkg19CustomElements04.createL_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.createL_ok

/-- info: 'SvelteElements.Pkg19CustomElements04.created_with_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.created_with_own

/-- info: 'SvelteElements.Pkg19CustomElements04.reach_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.reach_ok

/-- info: 'SvelteElements.Pkg19CustomElements04.reach_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.reach_get

/-- info: 'SvelteElements.Pkg19CustomElements04.reach_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.reach_created

/-- info: 'SvelteElements.Pkg19CustomElements04.not_due_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.not_due_same

/-- info: 'SvelteElements.Pkg19CustomElements04.same_value_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.same_value_pending

/-- info: 'SvelteElements.Pkg19CustomElements04.Examples.eqLaws_toy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.Examples.eqLaws_toy

/-- info: 'SvelteElements.Pkg19CustomElements04.Examples.freshLaws_toy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.Examples.freshLaws_toy

/-- info: 'SvelteElements.Pkg19CustomElements04.Examples.mixLaw_toy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements04.Examples.mixLaw_toy
