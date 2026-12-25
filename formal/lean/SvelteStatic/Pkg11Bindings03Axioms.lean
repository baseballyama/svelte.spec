/-
  Annex D.5 (SvelteStatic): axiom audit of the package 11-bindings-03, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules `Pkg11Bindings03*.lean` is listed here; those of
  `Pkg11Bindings03Whole.lean` are at the end.
-/

import SvelteStatic.Pkg11Bindings03Examples

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.nil

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.cons

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.append

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.flatMap

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.map

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.filterMap

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.warn

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.noneO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.noneO

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.someO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.someO

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.noneC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.noneC

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.someC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.someC

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.mapO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.mapO

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.toListMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.toListMap

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.validateFlat_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.validateFlat_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkValue_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkValue_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.foldlM_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.foldlM_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.validate_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.validate_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkCompileOptions_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkCompileOptions_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.validateTagName_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.validateTagName_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.ite_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.ite_error

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.readCustomElement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.readCustomElement_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkOptionsAttributes_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkOptionsAttributes_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkCustomElementProps_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkCustomElementProps_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkStructure_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkStructure_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkPlacement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkPlacement_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkAutoClosed_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkAutoClosed_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkElements_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkElements_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkRuneUsage_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkRuneUsage_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkTags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkTags_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkCustomRenderer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkCustomRenderer_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkTypeScript_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkTypeScript_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkBidi_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkBidi_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.ignoreWordCode_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.ignoreWordCode_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.wordDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.wordDiags_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.checkIgnoreWords_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.checkIgnoreWords_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.complexDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.complexDiags_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.ruleDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.ruleDiags_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.nodesDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.nodesDiags_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.Clean.nodeDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Clean.nodeDiags_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.not_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.not_ok

/-- info: 'SvelteStatic.Pkg11Bindings03.error_code' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.error_code

/-- info: 'SvelteStatic.Pkg11Bindings03.not_clean' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.not_clean

/-- info: 'SvelteStatic.Pkg11Bindings03.mem_checkAll_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.mem_checkAll_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.mem_checkAllScoped_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.mem_checkAllScoped_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.restricts_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.restricts_table

/-- info: 'SvelteStatic.Pkg11Bindings03.bindingName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.bindingName_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.table_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.table_cases

/-- info: 'SvelteStatic.Pkg11Bindings03.restricts_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.restricts_unique

/-- info: 'SvelteStatic.Pkg11Bindings03.all_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.all_text

/-- info: 'SvelteStatic.Pkg11Bindings03.text_of_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.text_of_map

/-- info: 'SvelteStatic.Pkg11Bindings03.value_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.value_cases

/-- info: 'SvelteStatic.Pkg11Bindings03.attr_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.attr_cases

/-- info: 'SvelteStatic.Pkg11Bindings03.violates_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.violates_allowed

/-- info: 'SvelteStatic.Pkg11Bindings03.violates_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.violates_table

/-- info: 'SvelteStatic.Pkg11Bindings03.validate_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.validate_after

/-- info: 'SvelteStatic.Pkg11Bindings03.after_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.after_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.validate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.validate_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.violates_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.violates_unique

/-- info: 'SvelteStatic.Pkg11Bindings03.elementName_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.elementName_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.elementName_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.elementName_unique

/-- info: 'SvelteStatic.Pkg11Bindings03.component_no_name' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.component_no_name

/-- info: 'SvelteStatic.Pkg11Bindings03.mem_checkBindings_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.mem_checkBindings_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.reported_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.reported_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.component_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.component_never

/-- info: 'SvelteStatic.Pkg11Bindings03.at_directive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.at_directive_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.one_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.one_code

/-- info: 'SvelteStatic.Pkg11Bindings03.invalid_name_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.invalid_name_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.unknown_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.unknown_name

/-- info: 'SvelteStatic.Pkg11Bindings03.names_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.names_lower

/-- info: 'SvelteStatic.Pkg11Bindings03.case_sensitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.case_sensitive

/-- info: 'SvelteStatic.Pkg11Bindings03.further_colon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.further_colon

/-- info: 'SvelteStatic.Pkg11Bindings03.invalid_target_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.invalid_target_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.valid_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.valid_elements

/-- info: 'SvelteStatic.Pkg11Bindings03.invalid_elements_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.invalid_elements_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.general_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.general_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.general_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.general_accepted

/-- info: 'SvelteStatic.Pkg11Bindings03.this_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.this_accepted

/-- info: 'SvelteStatic.Pkg11Bindings03.focused_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.focused_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.input_type_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.input_type_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.input_type_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.input_type_value

/-- info: 'SvelteStatic.Pkg11Bindings03.checked_type_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.checked_type_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.files_type_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.files_type_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.select_multiple_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.select_multiple_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.offset_width_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.offset_width_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.other_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.other_dimensions

/-- info: 'SvelteStatic.Pkg11Bindings03.offset_width_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.offset_width_names

/-- info: 'SvelteStatic.Pkg11Bindings03.contenteditable_missing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.contenteditable_missing_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.contenteditable_dynamic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.contenteditable_dynamic_iff

/-- info: 'SvelteStatic.Pkg11Bindings03.contenteditable_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.contenteditable_static

/-- info: 'SvelteStatic.Pkg11Bindings03.find_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.find_rule

/-- info: 'SvelteStatic.Pkg11Bindings03.first_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.first_find

/-- info: 'SvelteStatic.Pkg11Bindings03.absent_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.absent_find

/-- info: 'SvelteStatic.Pkg11Bindings03.violates_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.violates_names

/-- info: 'SvelteStatic.Pkg11Bindings03.ruleAttributes_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.ruleAttributes_insert

/-- info: 'SvelteStatic.Pkg11Bindings03.attribute_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.attribute_names

/-- info: 'SvelteStatic.Pkg11Bindings03.ignored_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.ignored_item

/-- info: 'SvelteStatic.Pkg11Bindings03.ignored_spread' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.ignored_spread

/-- info: 'SvelteStatic.Pkg11Bindings03.ignored_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.ignored_case

/-- info: 'SvelteStatic.Pkg11Bindings03.uppercase_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.uppercase_type

/-- info: 'SvelteStatic.Pkg11Bindings03.target_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.target_value

/-- info: 'SvelteStatic.Pkg11Bindings03.component_no_diags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.component_no_diags

/-- info: 'SvelteStatic.Pkg11Bindings03.component_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.component_accepted

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.inT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.inT

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.hasBind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.hasBind

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.distinct0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.distinct0

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.distinct1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.distinct1

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.first1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.first1

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.absent0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.absent0

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.absent1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.absent1

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.static' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.static

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.dyn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.dyn

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.notInput' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.notInput

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.notSelect' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.notSelect

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.child_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.child_plain

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.member_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.member_ok

/-- info: 'SvelteStatic.Pkg11Bindings03.title_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.title_site

/-- info: 'SvelteStatic.Pkg11Bindings03.target_noText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.target_noText

/-- info: 'SvelteStatic.Pkg11Bindings03.bind_adds_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.bind_adds_nothing

/-- info: 'SvelteStatic.Pkg11Bindings03.host_bind_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.host_bind_errors

/-- info: 'SvelteStatic.Pkg11Bindings03.binds_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.binds_accepted

/-- info: 'SvelteStatic.Pkg11Bindings03.NoError.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.NoError.nil

/-- info: 'SvelteStatic.Pkg11Bindings03.NoError.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.NoError.append

/-- info: 'SvelteStatic.Pkg11Bindings03.NoError.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.NoError.flatMap

/-- info: 'SvelteStatic.Pkg11Bindings03.NoError.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.NoError.one

/-- info: 'SvelteStatic.Pkg11Bindings03.NoError.warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.NoError.warn

/-- info: 'SvelteStatic.Pkg11Bindings03.NoError.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.NoError.map

/-- info: 'SvelteStatic.Pkg11Bindings03.bidi_noError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.bidi_noError

/-- info: 'SvelteStatic.Pkg11Bindings03.words_noError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.words_noError

/-- info: 'SvelteStatic.Pkg11Bindings03.ignore_noError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.ignore_noError

/-- info: 'SvelteStatic.Pkg11Bindings03.tag_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.tag_env

/-- info: 'SvelteStatic.Pkg11Bindings03.scope_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.scope_nil

/-- info: 'SvelteStatic.Pkg11Bindings03.others_noError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.others_noError

/-- info: 'SvelteStatic.Pkg11Bindings03.whole_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.whole_errors

/-- info: 'SvelteStatic.Pkg11Bindings03.general_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.general_whole

/-- info: 'SvelteStatic.Pkg11Bindings03.component_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.component_whole

/-- info: 'SvelteStatic.Pkg11Bindings03.rest_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.rest_accepted

/-- info: 'SvelteStatic.Pkg11Bindings03.svelteComponent_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.svelteComponent_rest

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.member_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.member_plain

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.member_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.member_codes

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.member_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.member_binds

/-- info: 'SvelteStatic.Pkg11Bindings03.Examples.inIf_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings03.Examples.inIf_plain
