/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-12: the axioms that the theorems use. A theorem that used
  another axiom, or `sorry`, would make the build fail.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy12Command
import SvelteRender.Pkg91AnnexBLegacy12Examples

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.mount_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.mount_spec

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.flush_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.flush_spec

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.reach_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.reach_good

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.reach_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.reach_shows

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.dest_takes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.dest_takes

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.dest_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.dest_total

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.let_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.let_value

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.let_value_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.let_value_name

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.let_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.let_other

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.param_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.param_read

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.before_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.before_eq

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.slotObj_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.slotObj_total

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.slotObj_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.slotObj_get

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.slotProp_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.slotProp_attr

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.slotProp_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.slotProp_spread

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.child_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.child_prop

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.child_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.child_slots

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.child_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.child_value

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.at_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.at_shows

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.at_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.at_lookup

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.avail_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.avail_of

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.CompAt.shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.CompAt.shows

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.compAt_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.compAt_exists

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.slotAt_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.slotAt_exists

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.slot_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.slot_element

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.content_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.content_shown

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.fallback_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.fallback_shown

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.let_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.let_read

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.let_destructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.let_destructure

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.let_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.let_rename

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.let_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.let_default

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.nested_look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.nested_look

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.let_named_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.let_named_slot

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.el_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.el_shown

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.frag_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.frag_shown

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.let_named_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.let_named_element

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.let_named_fragment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.let_named_fragment

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.let_slotted_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.let_slotted_component

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.usesLet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.usesLet_iff

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.children_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.children_bound

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.invalid_passed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.invalid_passed

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.render_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.render_throws

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.let_children_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.let_children_invalid

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.snipNamed_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.snipNamed_mem

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.snipNamed_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.snipNamed_some

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.mem_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.mem_keys

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.lookup_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.lookup_const

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.slots_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.slots_get

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.kid_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.kid_bound

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.kid_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.kid_attr

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.propOf_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.propOf_absent

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.passed_absent' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.passed_absent

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.kid_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.kid_none

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.slots_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.slots_value

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.created_kid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.created_kid

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.children_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.children_attribute

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.children_attribute_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.children_attribute_shown

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.slots_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.slots_runes

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.interop_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.interop_snippet

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.attribute_fills_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.attribute_fills_nothing

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.interop_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.interop_children

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.interop_children_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.interop_children_slot

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.server_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.server_same

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.server

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.Cmd.ops_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.Cmd.ops_lawful

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.Examples.lawful' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.Examples.lawful

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.Examples.positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.Examples.positions

/-- info: 'SvelteRender.Pkg91AnnexBLegacy12.content_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg91AnnexBLegacy12.content_wins
