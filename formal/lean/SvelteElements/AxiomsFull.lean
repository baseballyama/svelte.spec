/-
  Annex D.12 (SvelteElements): axiom audit of the files `SvelteElements/Full/*.lean` (custom
  elements beyond props, custom renderers beyond the renderer interface). Each `#guard_msgs` fails
  the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of these files is
  listed here (sec-annex-d-lean-checking, sec-annex-d-elements-full).
-/
import SvelteElements.Full.Command
import SvelteElements.Full.Snippets
import SvelteElements.Full.Server

/-- info: 'SvelteElements.CE.Full.shadow_default' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.shadow_default

/-- info: 'SvelteElements.CE.Full.shadow_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.shadow_none

/-- info: 'SvelteElements.CE.Full.shadow_init' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.shadow_init

/-- info: 'SvelteElements.CE.Full.define_defines' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.define_defines

/-- info: 'SvelteElements.CE.Full.define_twice' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.define_twice

/-- info: 'SvelteElements.CE.Full.define_hmr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.define_hmr

/-- info: 'SvelteElements.CE.Full.define_no_tag' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.define_no_tag

/-- info: 'SvelteElements.CE.Full.export_before' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.Full.export_before

/-- info: 'SvelteElements.CE.Full.export_after_destroy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.export_after_destroy

/-- info: 'SvelteElements.CE.Full.export_after_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.export_after_create

/-- info: 'SvelteElements.CE.Full.adopt_noop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.adopt_noop

/-- info: 'SvelteElements.CE.Full.createU_eq_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.createU_eq_create

/-- info: 'SvelteElements.CE.Full.adopt_frame' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.adopt_frame

/-- info: 'SvelteElements.CE.Full.adopt_keeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.adopt_keeps

/-- info: 'SvelteElements.CE.Full.adopt_absent' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.adopt_absent

/-- info: 'SvelteElements.CE.Full.adopt_takes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.adopt_takes

/-- info: 'SvelteElements.CE.Full.initialData_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.initialData_absent

/-- info: 'SvelteElements.CE.Full.reflect_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.reflect_own

/-- info: 'SvelteElements.CE.Full.upgrade_own_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.upgrade_own_property

/-- info: 'SvelteElements.CE.Full.attributeChanged_noinst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.attributeChanged_noinst

/-- info: 'SvelteElements.CE.Full.upgradeAttrs_noinst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.upgradeAttrs_noinst

/-- info: 'SvelteElements.CE.Full.upgrade_attribute_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.upgrade_attribute_wins

/-- info: 'SvelteElements.CE.Full.data_setter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.data_setter

/-- info: 'SvelteElements.CE.Full.data_defined_no_setter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.data_defined_no_setter

/-- info: 'SvelteElements.CE.Full.data_undefined_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.data_undefined_object

/-- info: 'SvelteElements.CE.Full.data_undefined_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.data_undefined_primitive

/-- info: 'SvelteElements.CE.Full.data_seen_sticky' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.data_seen_sticky

/-- info: 'SvelteElements.CE.Full.data_update_rewrites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.data_update_rewrites

/-- info: 'SvelteElements.CE.Full.spread_object_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.spread_object_attr

/-- info: 'SvelteElements.CE.Full.invReq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.invReq_run

/-- info: 'SvelteElements.CE.Full.dispatch_req' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.dispatch_req

/-- info: 'SvelteElements.CE.Full.dispatch_no_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.dispatch_no_instance

/-- info: 'SvelteElements.CE.Full.remove_before_creation_spec_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.remove_before_creation_spec_called

/-- info: 'SvelteElements.CE.Full.removeSpec_eq_removeReq_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.removeSpec_eq_removeReq_after

/-- info: 'SvelteElements.CE.Full.ref_violates_per_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.ref_violates_per_type

/-- info: 'SvelteElements.CE.Full.evalProp_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.evalProp_changed

/-- info: 'SvelteElements.CE.Full.evalAll_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.evalAll_changed

/-- info: 'SvelteElements.CE.Full.assignProp_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.assignProp_new

/-- info: 'SvelteElements.CE.Full.selfAssign_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.selfAssign_read

/-- info: 'SvelteElements.CE.Full.selfAssign_deferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.selfAssign_deferred

/-- info: 'SvelteElements.CE.Full.selfAssign_reflects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.selfAssign_reflects

/-- info: 'SvelteElements.CE.Full.selfAssign_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.selfAssign_same

/-- info: 'SvelteElements.Full.attr_listener_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.attr_listener_once

/-- info: 'SvelteElements.Full.balFrom_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Full.balFrom_append

/-- info: 'SvelteElements.Full.getAttr_setAttr_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Full.getAttr_setAttr_self

/-- info: 'SvelteElements.Full.getAttr_remAttr_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Full.getAttr_remAttr_self

/-- info: 'SvelteElements.Full.spreadSet_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.spreadSet_inv

/-- info: 'SvelteElements.Full.spread_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.spread_balanced

/-- info: 'SvelteElements.Full.connection_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Full.connection_error

/-- info: 'SvelteElements.Full.cross_restores' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Full.cross_restores

/-- info: 'SvelteElements.Full.withRenderer_restores' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Full.withRenderer_restores

/-- info: 'SvelteElements.Full.select_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.select_true

/-- info: 'SvelteElements.Full.select_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.select_string

/-- info: 'SvelteElements.Full.select_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.select_function

/-- info: 'SvelteElements.Full.select_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.select_attribute

/-- info: 'SvelteElements.Full.select_relative_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.select_relative_rejected

/-- info: 'SvelteElements.Full.dom_never_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Full.dom_never_rejected

/-- info: 'SvelteElements.Full.custom_rejected_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.custom_rejected_iff

/-- info: 'SvelteElements.Full.allowed_accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.allowed_accepted

/-- info: 'SvelteElements.Full.custom_no_html_rules' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Full.custom_no_html_rules

/-- info: 'SvelteElements.Full.custom_renderer_not_injected' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Full.custom_renderer_not_injected

/-- info: 'SvelteElements.Full.ssrList_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.ssrList_append

/-- info: 'SvelteElements.Full.prune_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.prune_node

/-- info: 'SvelteElements.Full.prune_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.prune_list

/-- info: 'SvelteElements.Full.server_renders_nothing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.server_renders_nothing

/-- info: 'SvelteElements.Full.ce_server_ordinary' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Full.ce_server_ordinary

/-- info: 'SvelteElements.Full.ce_server_no_css' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Full.ce_server_no_css

/-- info: 'SvelteElements.Full.create_renderer_resolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.create_renderer_resolution

/-- info: 'SvelteElements.CE.Full.slotsRecord_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.slotsRecord_spec

/-- info: 'SvelteElements.CE.Full.slots_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.slots_object

/-- info: 'SvelteElements.CE.Full.slot_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.slot_native

/-- info: 'SvelteElements.CE.Full.slot_no_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.slot_no_shadow

/-- info: 'SvelteElements.CE.Full.slotsRecord_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.slotsRecord_children

/-- info: 'SvelteElements.CE.Full.slot_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.slot_children

/-- info: 'SvelteElements.CE.Full.slot_children_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.slot_children_kept

/-- info: 'SvelteElements.CE.Full.slot_regular' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.slot_regular

/-- info: 'SvelteElements.Full.snippet_placed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Full.snippet_placed

/-- info: 'SvelteElements.Full.mismatch' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Full.mismatch

/-- info: 'SvelteElements.Full.dom_no_check' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Full.dom_no_check

/-- info: 'SvelteElements.Full.raw_in_custom' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Full.raw_in_custom

/-- info: 'SvelteElements.Full.slot_content_crosses' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Full.slot_content_crosses

/-- info: 'SvelteElements.Full.each_render_own_crossing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Full.each_render_own_crossing

/-- info: 'SvelteElements.CE.Full.step7_literal_drops_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.step7_literal_drops_attr

/-- info: 'SvelteElements.CE.Full.data_set_after_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.Full.data_set_after_remove
