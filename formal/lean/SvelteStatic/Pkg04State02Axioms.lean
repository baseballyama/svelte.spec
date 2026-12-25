/-
  Annex D.5 (SvelteStatic): axiom audit of the package 04-state-02, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules `Pkg04State02*.lean` is listed here, in file order.
-/
import SvelteStatic.Pkg04State02Examples

/-- info: 'SvelteStatic.Pkg04State02.ok_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.ok_of_check

/-- info: 'SvelteStatic.Pkg04State02.StateRuneCallee.four' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.StateRuneCallee.four

/-- info: 'SvelteStatic.Pkg04State02.ofName_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.ofName_four

/-- info: 'SvelteStatic.Pkg04State02.preds_four' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.preds_four

/-- info: 'SvelteStatic.Pkg04State02.codes_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.codes_four

/-- info: 'SvelteStatic.Pkg04State02.StateCall.site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.StateCall.site

/-- info: 'SvelteStatic.Pkg04State02.mem_stateDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.mem_stateDiags

/-- info: 'SvelteStatic.Pkg04State02.rune_not_exported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.rune_not_exported

/-- info: 'SvelteStatic.Pkg04State02.mem_exportDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.mem_exportDiags

/-- info: 'SvelteStatic.Pkg04State02.mem_diags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.mem_diags

/-- info: 'SvelteStatic.Pkg04State02.StateCall.diags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.StateCall.diags

/-- info: 'SvelteStatic.Pkg04State02.placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.placement_iff

/-- info: 'SvelteStatic.Pkg04State02.placement_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.placement_valid

/-- info: 'SvelteStatic.Pkg04State02.placement_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.placement_declaration

/-- info: 'SvelteStatic.Pkg04State02.under_parent' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.under_parent

/-- info: 'SvelteStatic.Pkg04State02.occ_parent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.occ_parent

/-- info: 'SvelteStatic.Pkg04State02.optional_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.optional_parent

/-- info: 'SvelteStatic.Pkg04State02.optional_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.optional_invalid

/-- info: 'SvelteStatic.Pkg04State02.constructor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.constructor_iff

/-- info: 'SvelteStatic.Pkg04State02.constructor_operand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.constructor_operand

/-- info: 'SvelteStatic.Pkg04State02.anywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.anywhere

/-- info: 'SvelteStatic.Pkg04State02.anywhere_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.anywhere_iff

/-- info: 'SvelteStatic.Pkg04State02.stateCall_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.stateCall_erase

/-- info: 'SvelteStatic.Pkg04State02.placement_ts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.placement_ts_iff

/-- info: 'SvelteStatic.Pkg04State02.const_tag_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.const_tag_invalid

/-- info: 'SvelteStatic.Pkg04State02.const_tag_optional_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.const_tag_optional_invalid

/-- info: 'SvelteStatic.Pkg04State02.anywhere_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.anywhere_template

/-- info: 'SvelteStatic.Pkg04State02.isStateInit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.isStateInit_iff

/-- info: 'SvelteStatic.Pkg04State02.mem_reassigns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.mem_reassigns

/-- info: 'SvelteStatic.Pkg04State02.denotes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.denotes_iff

/-- info: 'SvelteStatic.Pkg04State02.isReassigned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.isReassigned_iff

/-- info: 'SvelteStatic.Pkg04State02.stateDiags_not_exported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.stateDiags_not_exported

/-- info: 'SvelteStatic.Pkg04State02.export_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.export_iff

/-- info: 'SvelteStatic.Pkg04State02.export_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.export_codes

/-- info: 'SvelteStatic.Pkg04State02.not_derived_of_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.not_derived_of_state

/-- info: 'SvelteStatic.Pkg04State02.Exports.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.Exports.mem

/-- info: 'SvelteStatic.Pkg04State02.invalid_export_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.invalid_export_iff

/-- info: 'SvelteStatic.Pkg04State02.not_reassigned_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.not_reassigned_accepted

/-- info: 'SvelteStatic.Pkg04State02.member_no_target' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.member_no_target

/-- info: 'SvelteStatic.Pkg04State02.instance_specifier_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.instance_specifier_accepted

/-- info: 'SvelteStatic.Pkg04State02.script_frag_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.script_frag_erase

/-- info: 'SvelteStatic.Pkg04State02.module_declaration_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.module_declaration_iff

/-- info: 'SvelteStatic.Pkg04State02.component_declaration_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.component_declaration_iff

/-- info: 'SvelteStatic.Pkg04State02.component_specifier_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.component_specifier_iff

/-- info: 'SvelteStatic.Pkg04State02.module_reference_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.module_reference_iff

/-- info: 'SvelteStatic.Pkg04State02.component_instance_specifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.component_instance_specifier

/-- info: 'SvelteStatic.Pkg04State02.stateCall_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.stateCall_of_free

/-- info: 'SvelteStatic.Pkg04State02.Inside.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.Inside.refl

/-- info: 'SvelteStatic.Pkg04State02.below_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.below_list

/-- info: 'SvelteStatic.Pkg04State02.below_stmts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.below_stmts

/-- info: 'SvelteStatic.Pkg04State02.below_decls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.below_decls

/-- info: 'SvelteStatic.Pkg04State02.kids_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.kids_below

/-- info: 'SvelteStatic.Pkg04State02.sw_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.sw_inside

/-- info: 'SvelteStatic.Pkg04State02.site_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.site_chain

/-- info: 'SvelteStatic.Pkg04State02.resolve_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.resolve_inside

/-- info: 'SvelteStatic.Pkg04State02.RefOcc.kid' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.RefOcc.kid

/-- info: 'SvelteStatic.Pkg04State02.bound_occ' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.bound_occ

/-- info: 'SvelteStatic.Pkg04State02.boundL_occ' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.boundL_occ

/-- info: 'SvelteStatic.Pkg04State02.target_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.target_iff

/-- info: 'SvelteStatic.Pkg04State02.target_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.target_site

/-- info: 'SvelteStatic.Pkg04State02.target_reassigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.target_reassigns

/-- info: 'SvelteStatic.Pkg04State02.resolveIn_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.resolveIn_name

/-- info: 'SvelteStatic.Pkg04State02.not_reassigned_of_no_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.not_reassigned_of_no_target

/-- info: 'SvelteStatic.Pkg04State02.module_reassigned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.module_reassigned_iff

/-- info: 'SvelteStatic.Pkg04State02.keypath_not_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.keypath_not_export

/-- info: 'SvelteStatic.Pkg04State02.not_export_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.not_export_code

/-- info: 'SvelteStatic.Pkg04State02.not_export_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.not_export_code

/-- info: 'SvelteStatic.Pkg04State02.reports_export_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.reports_export_iff

/-- info: 'SvelteStatic.Pkg04State02.ex_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.ex_place

/-- info: 'SvelteStatic.Pkg04State02.ex_ctor_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.ex_ctor_return

/-- info: 'SvelteStatic.Pkg04State02.ex_ctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.ex_ctor

/-- info: 'SvelteStatic.Pkg04State02.ex_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.ex_any

/-- info: 'SvelteStatic.Pkg04State02.ex_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.ex_export

/-- info: 'SvelteStatic.Pkg04State02.ex_export_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.ex_export_rest

/-- info: 'SvelteStatic.Pkg04State02.ex_export_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.ex_export_member

/-- info: 'SvelteStatic.Pkg04State02.ex_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.ex_spec

/-- info: 'SvelteStatic.Pkg04State02.ex_spec_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.ex_spec_exports

/-- info: 'SvelteStatic.Pkg04State02.ex_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.ex_component

/-- info: 'SvelteStatic.Pkg04State02.ex_component_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State02.ex_component_ok

/-- info: 'SvelteStatic.Pkg04State02.inside_label' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State02.inside_label

/-- info: 'SvelteStatic.Pkg04State02.not_export_code'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State02.not_export_code'
