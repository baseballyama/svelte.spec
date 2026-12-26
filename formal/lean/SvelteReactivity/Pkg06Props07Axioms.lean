/-
  Package 06-props-07: the axioms on which the theorems of `SvelteReactivity/Pkg06Props07*.lean` depend (props.rest.contents, props.identifier.contents, props.rest.reactive, props.rest.readonly, props.rest.reassign). The build fails if a theorem comes to depend on another axiom.
-/
import SvelteReactivity.Pkg06Props07Examples

/-- info: 'SvelteReactivity.Pkg06Props07.visible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.visible_iff

/-- info: 'SvelteReactivity.Pkg06Props07.visible_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.visible_name

/-- info: 'SvelteReactivity.Pkg06Props07.numeric_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.numeric_hidden

/-- info: 'SvelteReactivity.Pkg06Props07.symbol_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.symbol_visible

/-- info: 'SvelteReactivity.Pkg06Props07.rest_exposes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_exposes

/-- info: 'SvelteReactivity.Pkg06Props07.rest_hides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_hides

/-- info: 'SvelteReactivity.Pkg06Props07.rest_keys_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_keys_iff

/-- info: 'SvelteReactivity.Pkg06Props07.addNew_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.addNew_cons

/-- info: 'SvelteReactivity.Pkg06Props07.addNew_filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.addNew_filter

/-- info: 'SvelteReactivity.Pkg06Props07.rest_keys_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_keys_layers

/-- info: 'SvelteReactivity.Pkg06Props07.gop_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.gop_kept

/-- info: 'SvelteReactivity.Pkg06Props07.enumKeys_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.enumKeys_all

/-- info: 'SvelteReactivity.Pkg06Props07.objectKeys_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.objectKeys_iff

/-- info: 'SvelteReactivity.Pkg06Props07.copyKeys_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.copyKeys_all

/-- info: 'SvelteReactivity.Pkg06Props07.copyRest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.copyRest_iff

/-- info: 'SvelteReactivity.Pkg06Props07.propsHas_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.propsHas_prop

/-- info: 'SvelteReactivity.Pkg06Props07.static_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.static_keeps

/-- info: 'SvelteReactivity.Pkg06Props07.identifier_exposes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.identifier_exposes

/-- info: 'SvelteReactivity.Pkg06Props07.Adds.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.Adds.append

/-- info: 'SvelteReactivity.Pkg06Props07.Adds.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.Adds.reverse

/-- info: 'SvelteReactivity.Pkg06Props07.reserved_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.reserved_get

/-- info: 'SvelteReactivity.Pkg06Props07.reserved_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.reserved_has

/-- info: 'SvelteReactivity.Pkg06Props07.reserved_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.reserved_keys

/-- info: 'SvelteReactivity.Pkg06Props07.rest_same_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_same_run

/-- info: 'SvelteReactivity.Pkg06Props07.hidden_same_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.hidden_same_run

/-- info: 'SvelteReactivity.Pkg06Props07.rest_attribute_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_attribute_live

/-- info: 'SvelteReactivity.Pkg06Props07.rest_spread_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_spread_live

/-- info: 'SvelteReactivity.Pkg06Props07.rest_mount_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_mount_live

/-- info: 'SvelteReactivity.Pkg06Props07.rest_keys_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_keys_live

/-- info: 'SvelteReactivity.Pkg06Props07.rest_spread_keys_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_spread_keys_live

/-- info: 'SvelteReactivity.Pkg06Props07.rest_state_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_state_updates

/-- info: 'SvelteReactivity.Pkg06Props07.rest_property_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_property_updates

/-- info: 'SvelteReactivity.Pkg06Props07.rest_read_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_read_after

/-- info: 'SvelteReactivity.Pkg06Props07.assign_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.assign_throws

/-- info: 'SvelteReactivity.Pkg06Props07.write_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.write_throws

/-- info: 'SvelteReactivity.Pkg06Props07.assign_updates_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.assign_updates_nothing

/-- info: 'SvelteReactivity.Pkg06Props07.assignVar_only' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.assignVar_only

/-- info: 'SvelteReactivity.Pkg06Props07.slotVal_slotOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.slotVal_slotOf

/-- info: 'SvelteReactivity.Pkg06Props07.assigned_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.assigned_read

/-- info: 'SvelteReactivity.Pkg06Props07.reassign_updates_nothing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.reassign_updates_nothing

/-- info: 'SvelteReactivity.Pkg06Props07.reassign_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.reassign_flush

/-- info: 'SvelteReactivity.Pkg06Props07.variable_no_dependency' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.variable_no_dependency

/-- info: 'SvelteReactivity.Pkg06Props07.identifier_exactly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.identifier_exactly

/-- info: 'SvelteReactivity.Pkg06Props07.rest_state_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_state_live

/-- info: 'SvelteReactivity.Pkg06Props07.rest_bind_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_bind_live

/-- info: 'SvelteReactivity.Pkg06Props07.rest_removal_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_removal_updates

/-- info: 'SvelteReactivity.Pkg06Props07.rest_keys_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.rest_keys_update

/-- info: 'SvelteReactivity.Pkg06Props07.of_mem_addSigs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.of_mem_addSigs

/-- info: 'SvelteReactivity.Pkg06Props07.reader_not_updated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props07.reader_not_updated
