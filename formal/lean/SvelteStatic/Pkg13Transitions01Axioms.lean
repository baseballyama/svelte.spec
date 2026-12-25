/-
  Annex D.3 (SvelteStatic): axiom audit of the package 13-transitions-01, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules `Pkg13Transitions01*.lean` of this library is listed here, in file order.
-/

import SvelteStatic.Pkg13Transitions01Examples


/-- info: 'SvelteStatic.Pkg13Transitions01.nested_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.nested_visit

/-- info: 'SvelteStatic.Pkg13Transitions01.visit_of_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.visit_of_frag

/-- info: 'SvelteStatic.Pkg13Transitions01.frag_of_visitNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.frag_of_visitNodes

/-- info: 'SvelteStatic.Pkg13Transitions01.frag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.frag_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.inTemplate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.inTemplate_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_nil

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_cons

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_append

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_flatMap

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_map

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_filterMap

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_warn

/-- info: 'SvelteStatic.Pkg13Transitions01.cleanO_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.cleanO_none

/-- info: 'SvelteStatic.Pkg13Transitions01.cleanO_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.cleanO_some

/-- info: 'SvelteStatic.Pkg13Transitions01.cleanO_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.cleanO_map

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_toList_map

/-- info: 'SvelteStatic.Pkg13Transitions01.cleanC_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.cleanC_none

/-- info: 'SvelteStatic.Pkg13Transitions01.cleanC_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.cleanC_some

/-- info: 'SvelteStatic.Pkg13Transitions01.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.cleanO_bind

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg13Transitions01.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkArguments

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_storeDiags

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkStores

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkMode

/-- info: 'SvelteStatic.Pkg13Transitions01.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkBinds

/-- info: 'SvelteStatic.Pkg13Transitions01.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_callDiags

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_walk

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkRunes

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkProps

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkAttributeDuplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_dups

/-- info: 'SvelteStatic.Pkg13Transitions01.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg13Transitions01.inTemplate_iff_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.inTemplate_iff_placed

/-- info: 'SvelteStatic.Pkg13Transitions01.notSingleChunk_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.notSingleChunk_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.notSingleChunk_text' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.notSingleChunk_text

/-- info: 'SvelteStatic.Pkg13Transitions01.singleExpression_isNone_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.singleExpression_isNone_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.invalidValue_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.invalidValue_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.whiteSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.whiteSpace_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.significant_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.significant_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.two_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.two_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.moreThanOne_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.moreThanOne_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.kind_beq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.kind_beq

/-- info: 'SvelteStatic.Pkg13Transitions01.isKind_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.isKind_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.count_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.count_eq

/-- info: 'SvelteStatic.Pkg13Transitions01.count_gt_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.count_gt_one

/-- info: 'SvelteStatic.Pkg13Transitions01.count_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.count_pos

/-- info: 'SvelteStatic.Pkg13Transitions01.Twice.has' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.Twice.has

/-- info: 'SvelteStatic.Pkg13Transitions01.mem_ite_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.mem_ite_of

/-- info: 'SvelteStatic.Pkg13Transitions01.mem_nameValue' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.mem_nameValue

/-- info: 'SvelteStatic.Pkg13Transitions01.mem_directiveDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.mem_directiveDiags_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.mem_elementDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.mem_elementDiags_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.severity_of_watched

/-- info: 'SvelteStatic.Pkg13Transitions01.mem_checkOptionsElement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.mem_checkOptionsElement_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.mem_base_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.mem_check_iff_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.mem_check_iff_base

/-- info: 'SvelteStatic.Pkg13Transitions01.checkAwait_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.checkAwait_code

/-- info: 'SvelteStatic.Pkg13Transitions01.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.mem_check_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.directive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.directive_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.directive_name_missing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.directive_name_missing_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.name_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.name_missing

/-- info: 'SvelteStatic.Pkg13Transitions01.directive_value_invalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.directive_value_invalid_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.value_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.value_invalid

/-- info: 'SvelteStatic.Pkg13Transitions01.value_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.value_rejected

/-- info: 'SvelteStatic.Pkg13Transitions01.element_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.element_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.transition_duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.transition_duplicate_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.transition_conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.transition_conflict_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.component_transition_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.component_transition_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.component_transition_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.component_transition_rejected

/-- info: 'SvelteStatic.Pkg13Transitions01.animation_duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.animation_duplicate_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.placed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.placed_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.animation_missing_key_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.animation_missing_key_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.animation_placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.animation_placement_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.animate_else_no_diagnostic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.animate_else_no_diagnostic

/-- info: 'SvelteStatic.Pkg13Transitions01.role_of_nodeFrags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.role_of_nodeFrags

/-- info: 'SvelteStatic.Pkg13Transitions01.mem_fragOccs_directive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.mem_fragOccs_directive

/-- info: 'SvelteStatic.Pkg13Transitions01.mem_fragOccs_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.mem_fragOccs_attach

/-- info: 'SvelteStatic.Pkg13Transitions01.fragOccs_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.fragOccs_role

/-- info: 'SvelteStatic.Pkg13Transitions01.mem_binds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.mem_binds_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.arrow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.arrow_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.mem_checkAwait_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.mem_checkAwait_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.illegal_await_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.illegal_await_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.params_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.params_mem

/-- info: 'SvelteStatic.Pkg13Transitions01.params_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.params_await

/-- info: 'SvelteStatic.Pkg13Transitions01.params_await_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.params_await_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.params_await_without_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.params_await_without_option

/-- info: 'SvelteStatic.Pkg13Transitions01.topLevelAwait_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.topLevelAwait_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.params_await_trees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.params_await_trees

/-- info: 'SvelteStatic.Pkg13Transitions01.function_no_await' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.function_no_await

/-- info: 'SvelteStatic.Pkg13Transitions01.awaitIn_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.awaitIn_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.mem_take_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.mem_take_one

/-- info: 'SvelteStatic.Pkg13Transitions01.params_await_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.params_await_code

/-- info: 'SvelteStatic.Pkg13Transitions01.isIntro_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.isIntro_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.isOutro_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.isOutro_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.directiveError_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.directiveError_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.Describes.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.Describes.push

/-- info: 'SvelteStatic.Pkg13Transitions01.scan_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.scan_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.noError_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.noError_nil

/-- info: 'SvelteStatic.Pkg13Transitions01.describes_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.describes_nil

/-- info: 'SvelteStatic.Pkg13Transitions01.first_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.first_error_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.first_duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.first_duplicate_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.first_conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.first_conflict_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.misplaced_before_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.misplaced_before_duplicate

/-- info: 'SvelteStatic.Pkg13Transitions01.count_directives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.count_directives

/-- info: 'SvelteStatic.Pkg13Transitions01.has_directives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.has_directives

/-- info: 'SvelteStatic.Pkg13Transitions01.first_error_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.first_error_reported

/-- info: 'SvelteStatic.Pkg13Transitions01.first_error_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.first_error_none_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.firstErrors_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.firstErrors_check

/-- info: 'SvelteStatic.Pkg13Transitions01.placeError_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.placeError_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.firstErrors_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.firstErrors_iff

/-- info: 'SvelteStatic.Pkg13Transitions01.motion_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.motion_congr

/-- info: 'SvelteStatic.Pkg13Transitions01.animate_else_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.animate_else_accepted

/-- info: 'SvelteStatic.Pkg13Transitions01.animate_else_accepted_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.animate_else_accepted_placed

/-- info: 'SvelteStatic.Pkg13Transitions01.Examples.inTemplate_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.Examples.inTemplate_p

/-- info: 'SvelteStatic.Pkg13Transitions01.Examples.distinct_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.Examples.distinct_p

/-- info: 'SvelteStatic.Pkg13Transitions01.Examples.distinct_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.Examples.distinct_items

/-- info: 'SvelteStatic.Pkg13Transitions01.Examples.frags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.Examples.frags

/-- info: 'SvelteStatic.Pkg13Transitions01.Examples.trees_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg13Transitions01.Examples.trees_iff
