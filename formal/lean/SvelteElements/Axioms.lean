/-
  Annex D.12 (SvelteElements): axiom audit. Each `#guard_msgs` fails the build if a theorem of the
  library depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. Every theorem of the library is listed here
  (sec-annex-d-lean-checking, sec-annex-d-elements-theorems).
-/
import SvelteElements.Independence
import SvelteElements.Crossing
import SvelteElements.HostProofs

/-- info: 'SvelteElements.hd_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.hd_inj

/-- info: 'SvelteElements.hd_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.hd_mono

/-- info: 'SvelteElements.lrel_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.lrel_mono

/-- info: 'SvelteElements.orel_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.orel_mono

/-- info: 'SvelteElements.recRel_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.recRel_mono

/-- info: 'SvelteElements.orel_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.orel_map

/-- info: 'SvelteElements.hd_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.hd_lt

/-- info: 'SvelteElements.corr_hd' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.corr_hd

/-- info: 'SvelteElements.upd_corr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.upd_corr

/-- info: 'SvelteElements.lrel_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.lrel_erase

/-- info: 'SvelteElements.lrel_ins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.lrel_ins

/-- info: 'SvelteElements.lrel_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.lrel_mem

/-- info: 'SvelteElements.lrel_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.lrel_head

/-- info: 'SvelteElements.lrel_last' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.lrel_last

/-- info: 'SvelteElements.lrel_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.lrel_next

/-- info: 'SvelteElements.indexIn_hd' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.indexIn_hd

/-- info: 'SvelteElements.orel_indexIn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.orel_indexIn

/-- info: 'SvelteElements.lrel_mem_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.lrel_mem_right

/-- info: 'SvelteElements.hasType_corr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.hasType_corr

/-- info: 'SvelteElements.hasType_some' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.hasType_some

/-- info: 'SvelteElements.hasType_of' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.hasType_of

/-- info: 'SvelteElements.detach_corr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.detach_corr

/-- info: 'SvelteElements.insert_corr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.insert_corr

/-- info: 'SvelteElements.okInsert_corr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.okInsert_corr

/-- info: 'SvelteElements.nextSibling_corr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.nextSibling_corr

/-- info: 'SvelteElements.alloc_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.alloc_corr

/-- info: 'SvelteElements.upd_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.upd_none

/-- info: 'SvelteElements.detach_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.detach_none

/-- info: 'SvelteElements.insert_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.insert_none

/-- info: 'SvelteElements.exec_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.exec_corr

/-- info: 'SvelteElements.mapM_lrel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.mapM_lrel

/-- info: 'SvelteElements.view_corr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.view_corr

/-- info: 'SvelteElements.renderer_independence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.renderer_independence

/-- info: 'SvelteElements.same_tree_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.same_tree_two

/-- info: 'SvelteElements.same_tree_as_domRenderer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.same_tree_as_domRenderer

-- `domLawful` is a definition that carries proofs (the contract for `domRenderer`); it is
-- audited as the theorems are.
/-- info: 'SvelteElements.domLawful' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.domLawful

/-- info: 'SvelteElements.teardownPre_no_destroy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.teardownPre_no_destroy

/-- info: 'SvelteElements.place_inPlace_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.place_inPlace_iff

/-- info: 'SvelteElements.place_embed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.place_embed

/-- info: 'SvelteElements.place_host' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.place_host

/-- info: 'SvelteElements.place_cannotCross_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.place_cannotCross_iff

/-- info: 'SvelteElements.dom_host_needs_embed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.dom_host_needs_embed

/-- info: 'SvelteElements.teardown_destroy_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.teardown_destroy_last

/-- info: 'SvelteElements.CE.getAttr_setAttr_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.getAttr_setAttr_same

/-- info: 'SvelteElements.CE.getAttr_setAttr_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.getAttr_setAttr_ne

/-- info: 'SvelteElements.CE.getAttr_remAttr_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.getAttr_remAttr_same

/-- info: 'SvelteElements.CE.getAttr_remAttr_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.getAttr_remAttr_ne

/-- info: 'SvelteElements.CE.getAttr_putAttr_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.getAttr_putAttr_same

/-- info: 'SvelteElements.CE.getAttr_putAttr_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.getAttr_putAttr_ne

/-- info: 'SvelteElements.CE.except_bind_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.except_bind_ok

/-- info: 'SvelteElements.CE.matches_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.matches_iff

/-- info: 'SvelteElements.CE.propName_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.propName_observed

/-- info: 'SvelteElements.CE.reflectL_frame_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.reflectL_frame_attrs

/-- info: 'SvelteElements.CE.reflectL_frame_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.reflectL_frame_data

/-- info: 'SvelteElements.CE.reflectL_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.reflectL_spec

/-- info: 'SvelteElements.CE.cur_evalProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.cur_evalProp

/-- info: 'SvelteElements.CE.evalProp_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.evalProp_props

/-- info: 'SvelteElements.CE.evalProp_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.evalProp_fresh

/-- info: 'SvelteElements.CE.evalAll_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.evalAll_spec

/-- info: 'SvelteElements.CE.snapshot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.snapshot_eq

/-- info: 'SvelteElements.CE.getAttr_foldr_set' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.getAttr_foldr_set

/-- info: 'SvelteElements.CE.snapshot_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.snapshot_declared

/-- info: 'SvelteElements.CE.cur_assignProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.cur_assignProp

/-- info: 'SvelteElements.CE.reflect_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.reflect_inst

/-- info: 'SvelteElements.CE.reflect_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.reflect_sound

/-- info: 'SvelteElements.CE.flush_reflects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.flush_reflects

/-- info: 'SvelteElements.CE.boolean_attr_prop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.boolean_attr_prop

/-- info: 'SvelteElements.CE.canon_idempotent_boolean' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.canon_idempotent_boolean

/-- info: 'SvelteElements.CE.canon_string' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.canon_string

/-- info: 'SvelteElements.CE.canon_number' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.canon_number

/-- info: 'SvelteElements.CE.canon_idempotent_number' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.canon_idempotent_number

/-- info: 'SvelteElements.CE.schedule_inst' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.schedule_inst

/-- info: 'SvelteElements.CE.flush_mem_schedule' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.flush_mem_schedule

/-- info: 'SvelteElements.CE.writeProp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.writeProp_spec

/-- info: 'SvelteElements.CE.attr_change_deferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.attr_change_deferred

/-- info: 'SvelteElements.CE.attr_same_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.attr_same_keeps

/-- info: 'SvelteElements.CE.attr_unobserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.attr_unobserved

/-- info: 'SvelteElements.CE.setProp_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.setProp_sync

/-- info: 'SvelteElements.CE.setProp_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.setProp_before

/-- info: 'SvelteElements.CE.setProp_expando' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.setProp_expando

/-- info: 'SvelteElements.CE.connect_deferred' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.connect_deferred

/-- info: 'SvelteElements.CE.move_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.move_keeps

/-- info: 'SvelteElements.CE.disconnect_destroys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.disconnect_destroys

/-- info: 'SvelteElements.CE.not_connected_no_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.not_connected_no_instance

/-- info: 'SvelteElements.CE.initialData_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.initialData_keeps

/-- info: 'SvelteElements.CE.reconnect_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.reconnect_creates
