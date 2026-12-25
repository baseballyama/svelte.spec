/-
  Annex D (sec-annex-d-static-placement), package 06-props-01: the axioms used by every theorem of the
  placement of the runes of chapter 06 over the syntax trees (`Pkg06Props01*.lean`,
  sec-annex-d-static-placement). `#guard_msgs` makes the build fail if a proof depends on another
  axiom: only `propext`, `Quot.sound` and `Classical.choice` of the Lean core library are allowed.
-/
import SvelteStatic.Pkg06Props01Command
import SvelteStatic.Pkg06Props01Scope

/-! ## `Pkg06Props01Thm.lean` -/

/-- info: 'SvelteStatic.Pkg06Props01.At.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.At.trans

/-- info: 'SvelteStatic.Pkg06Props01.at_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.at_mono

/-- info: 'SvelteStatic.Pkg06Props01.at_single' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.at_single

/-- info: 'SvelteStatic.Pkg06Props01.at_top' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.at_top

/-- info: 'SvelteStatic.Pkg06Props01.at_down' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.at_down

/-- info: 'SvelteStatic.Pkg06Props01.mem_occ_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.mem_occ_iff

/-- info: 'SvelteStatic.Pkg06Props01.mem_occs_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.mem_occs_iff

/-- info: 'SvelteStatic.Pkg06Props01.calleeOf_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.calleeOf_iff

/-- info: 'SvelteStatic.Pkg06Props01.considered_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.considered_nil

/-- info: 'SvelteStatic.Pkg06Props01.mem_placeDiags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.mem_placeDiags

/-- info: 'SvelteStatic.Pkg06Props01.mem_checkPlaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.mem_checkPlaced

/-- info: 'SvelteStatic.Pkg06Props01.mem_checkModulePlaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.mem_checkModulePlaced

/-- info: 'SvelteStatic.Pkg06Props01.checkPlaced_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.checkPlaced_other

/-- info: 'SvelteStatic.Pkg06Props01.place_beq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.place_beq

/-- info: 'SvelteStatic.Pkg06Props01.propsOk_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.propsOk_iff

/-- info: 'SvelteStatic.Pkg06Props01.propsIdOk_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.propsIdOk_iff

/-- info: 'SvelteStatic.Pkg06Props01.bindableOk_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.bindableOk_iff

/-- info: 'SvelteStatic.Pkg06Props01.traceFn_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.traceFn_iff

/-- info: 'SvelteStatic.Pkg06Props01.ite_none_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.ite_none_some

/-- info: 'SvelteStatic.Pkg06Props01.placeCode_props' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.placeCode_props

/-- info: 'SvelteStatic.Pkg06Props01.placeCode_propsId' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.placeCode_propsId

/-- info: 'SvelteStatic.Pkg06Props01.placeCode_bindable' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.placeCode_bindable

/-- info: 'SvelteStatic.Pkg06Props01.placeCode_host' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.placeCode_host

/-- info: 'SvelteStatic.Pkg06Props01.placeCode_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.placeCode_trace

/-- info: 'SvelteStatic.Pkg06Props01.callee_rune' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.callee_rune

/-- info: 'SvelteStatic.Pkg06Props01.code_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.code_rune

/-- info: 'SvelteStatic.Pkg06Props01.reported_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.reported_iff

/-- info: 'SvelteStatic.Pkg06Props01.props_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.props_placement

/-- info: 'SvelteStatic.Pkg06Props01.props_placement_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.props_placement_module

/-- info: 'SvelteStatic.Pkg06Props01.propsId_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.propsId_placement

/-- info: 'SvelteStatic.Pkg06Props01.propsId_placement_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.propsId_placement_module

/-- info: 'SvelteStatic.Pkg06Props01.bindable_location' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.bindable_location

/-- info: 'SvelteStatic.Pkg06Props01.bindable_location_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.bindable_location_module

/-- info: 'SvelteStatic.Pkg06Props01.host_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.host_placement

/-- info: 'SvelteStatic.Pkg06Props01.host_placement_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.host_placement_module

/-- info: 'SvelteStatic.Pkg06Props01.trace_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.trace_placement

/-- info: 'SvelteStatic.Pkg06Props01.trace_placement_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.trace_placement_module

/-- info: 'SvelteStatic.Pkg06Props01.trace_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.trace_generator

/-- info: 'SvelteStatic.Pkg06Props01.trace_generator_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.trace_generator_module

/-! ## `Pkg06Props01Call.lean` -/

/-- info: 'SvelteStatic.Pkg06Props01.nameSpansL_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.nameSpansL_eq

/-- info: 'SvelteStatic.Pkg06Props01.nameSpans_children' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.nameSpans_children

/-- info: 'SvelteStatic.Pkg06Props01.flatMap_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.flatMap_unique

/-- info: 'SvelteStatic.Pkg06Props01.flatMap_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.flatMap_part

/-- info: 'SvelteStatic.Pkg06Props01.flatMap_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.flatMap_same

/-- info: 'SvelteStatic.Pkg06Props01.at_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.at_name

/-- info: 'SvelteStatic.Pkg06Props01.at_ident_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.at_ident_unique

/-- info: 'SvelteStatic.Pkg06Props01.callee_ident' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.callee_ident

/-- info: 'SvelteStatic.Pkg06Props01.callee_det' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.callee_det

/-- info: 'SvelteStatic.Pkg06Props01.runeCall_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.runeCall_unique

/-- info: 'SvelteStatic.Pkg06Props01.props_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.props_call

/-- info: 'SvelteStatic.Pkg06Props01.propsId_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.propsId_call

/-- info: 'SvelteStatic.Pkg06Props01.bindable_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.bindable_call

/-- info: 'SvelteStatic.Pkg06Props01.host_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.host_call

/-- info: 'SvelteStatic.Pkg06Props01.trace_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.trace_call

/-- info: 'SvelteStatic.Pkg06Props01.trace_call_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.trace_call_generator

/-- info: 'SvelteStatic.Pkg06Props01.Unbraced.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.Unbraced.spec

/-- info: 'SvelteStatic.Pkg06Props01.unbraced_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.unbraced_init

/-- info: 'SvelteStatic.Pkg06Props01.props_declaration_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.props_declaration_accepted

/-- info: 'SvelteStatic.Pkg06Props01.propsId_declaration_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.propsId_declaration_accepted

/-- info: 'SvelteStatic.Pkg06Props01.scope_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.scope_rejected

/-- info: 'SvelteStatic.Pkg06Props01.scopesOf_ne_nil_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.scopesOf_ne_nil_iff

/-- info: 'SvelteStatic.Pkg06Props01.isCE_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.isCE_iff

/-- info: 'SvelteStatic.Pkg06Props01.compEnv_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.compEnv_options

/-- info: 'SvelteStatic.Pkg06Props01.placement_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.placement_dev

/-- info: 'SvelteStatic.Pkg06Props01.placement_dev_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.placement_dev_module

/-- info: 'SvelteStatic.Pkg06Props01.bindable_module_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.bindable_module_rejected

/-! ## `Pkg06Props01Scope.lean` -/

/-- info: 'SvelteStatic.Pkg06Props01.chainFrom_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.chainFrom_append

/-- info: 'SvelteStatic.Pkg06Props01.mem_walkList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.mem_walkList

/-- info: 'SvelteStatic.Pkg06Props01.step_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.step_one

/-- info: 'SvelteStatic.Pkg06Props01.step_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.step_list

/-- info: 'SvelteStatic.Pkg06Props01.refs_nil_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.refs_nil_of

/-- info: 'SvelteStatic.Pkg06Props01.step_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.step_decls

/-- info: 'SvelteStatic.Pkg06Props01.step_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.step_walk

/-- info: 'SvelteStatic.Pkg06Props01.walk_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.walk_chain

/-- info: 'SvelteStatic.Pkg06Props01.analyze_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.analyze_chain

/-- info: 'SvelteStatic.Pkg06Props01.runeCall_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.runeCall_scope

/-! ## `Pkg06Props01Decl.lean` -/

/-- info: 'SvelteStatic.Pkg06Props01.eraseAnnL_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.eraseAnnL_eq

/-- info: 'SvelteStatic.Pkg06Props01.erase_annotated' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.erase_annotated

/-- info: 'SvelteStatic.Pkg06Props01.erase_plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.erase_plain

/-- info: 'SvelteStatic.Pkg06Props01.Unbraced.erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.Unbraced.erase

/-- info: 'SvelteStatic.Pkg06Props01.annotation_irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.annotation_irrelevant

/-- info: 'SvelteStatic.Pkg06Props01.annotated_props_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.annotated_props_accepted

/-- info: 'SvelteStatic.Pkg06Props01.itemsOf_find' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.itemsOf_find

/-- info: 'SvelteStatic.Pkg06Props01.inst_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.inst_items

/-- info: 'SvelteStatic.Pkg06Props01.mod_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.mod_items

/-- info: 'SvelteStatic.Pkg06Props01.varForm_not_import' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.varForm_not_import

/-- info: 'SvelteStatic.Pkg06Props01.item_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.item_names

/-- info: 'SvelteStatic.Pkg06Props01.names_filter' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.names_filter

/-- info: 'SvelteStatic.Pkg06Props01.items_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.items_names

/-- info: 'SvelteStatic.Pkg06Props01.declared_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.declared_names

/-- info: 'SvelteStatic.Pkg06Props01.module_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.module_names

/-- info: 'SvelteStatic.Pkg06Props01.any_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.any_names

/-- info: 'SvelteStatic.Pkg06Props01.implicit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.implicit_eq

/-- info: 'SvelteStatic.Pkg06Props01.lookup_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.lookup_isSome

/-- info: 'SvelteStatic.Pkg06Props01.scopeEnv_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.scopeEnv_isSome

/-- info: 'SvelteStatic.Pkg06Props01.checkProps_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.checkProps_eq

/-- info: 'SvelteStatic.Pkg06Props01.checkProps_kinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.checkProps_kinds

/-- info: 'SvelteStatic.Pkg06Props01.compEnv_rune_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.compEnv_rune_iff

/-- info: 'SvelteStatic.Pkg06Props01.compEnv_rune_of_analysis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.compEnv_rune_of_analysis

/-! ## `Pkg06Props01Refs.lean` -/

/-- info: 'SvelteStatic.Pkg06Props01.allBindingPat_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.allBindingPat_mem

/-- info: 'SvelteStatic.Pkg06Props01.shaped_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.shaped_iff

/-- info: 'SvelteStatic.Pkg06Props01.refs_walkList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.refs_walkList

/-- info: 'SvelteStatic.Pkg06Props01.refs_walkDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.refs_walkDecls

/-- info: 'SvelteStatic.Pkg06Props01.contains_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.contains_child

/-- info: 'SvelteStatic.Pkg06Props01.walk_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.walk_records

/-- info: 'SvelteStatic.Pkg06Props01.analyze_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.analyze_records

/-- info: 'SvelteStatic.Pkg06Props01.moduleRuneCall_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.moduleRuneCall_iff

/-- info: 'SvelteStatic.Pkg06Props01.module_call_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.module_call_rejected

/-- info: 'SvelteStatic.Pkg06Props01.compEnv_rune_moduleScript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.compEnv_rune_moduleScript

/-- info: 'SvelteStatic.Pkg06Props01.componentRuneCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.componentRuneCall

/-- info: 'SvelteStatic.Pkg06Props01.trace_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.trace_statement

/-- info: 'SvelteStatic.Pkg06Props01.chainFrom_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.chainFrom_outer

/-- info: 'SvelteStatic.Pkg06Props01.chainOf_ne_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props01.chainOf_ne_nil

/-- info: 'SvelteStatic.Pkg06Props01.chainOf_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg06Props01.chainOf_cons

/-- info: 'SvelteStatic.Pkg06Props01.varForm_value' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg06Props01.varForm_value

/-- info: 'SvelteStatic.Pkg06Props01.value_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg06Props01.value_names

/-- info: 'SvelteStatic.Pkg06Props01.modeOk_expr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg06Props01.modeOk_expr

/-- info: 'SvelteStatic.Pkg06Props01.modeOk_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg06Props01.modeOk_of
