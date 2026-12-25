/-
  Annex D.3 (SvelteStatic): axiom audit of the package 15-components-02, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg15Components02Walk.lean`, `Pkg15Components02Clean.lean`, `Pkg15Components02.lean` and
  `Pkg15Components02Examples.lean` is listed here, in file order.
-/

import SvelteStatic.Pkg15Components02Examples

/-- info: 'SvelteStatic.Pkg15Components02.seen_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.seen_visit

/-- info: 'SvelteStatic.Pkg15Components02.seen_of_elemIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.seen_of_elemIn

/-- info: 'SvelteStatic.Pkg15Components02.within_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.within_mono

/-- info: 'SvelteStatic.Pkg15Components02.within_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.within_self

/-- info: 'SvelteStatic.Pkg15Components02.within_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.within_of_visit

/-- info: 'SvelteStatic.Pkg15Components02.mem_fragVisits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.mem_fragVisits_iff

/-- info: 'SvelteStatic.Pkg15Components02.clean_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_nil

/-- info: 'SvelteStatic.Pkg15Components02.clean_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_cons

/-- info: 'SvelteStatic.Pkg15Components02.clean_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_append

/-- info: 'SvelteStatic.Pkg15Components02.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_flatMap

/-- info: 'SvelteStatic.Pkg15Components02.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_map

/-- info: 'SvelteStatic.Pkg15Components02.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_filterMap

/-- info: 'SvelteStatic.Pkg15Components02.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_warn

/-- info: 'SvelteStatic.Pkg15Components02.cleanO_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.cleanO_none

/-- info: 'SvelteStatic.Pkg15Components02.cleanO_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.cleanO_some

/-- info: 'SvelteStatic.Pkg15Components02.cleanO_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.cleanO_map

/-- info: 'SvelteStatic.Pkg15Components02.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_toList_map

/-- info: 'SvelteStatic.Pkg15Components02.cleanC_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.cleanC_none

/-- info: 'SvelteStatic.Pkg15Components02.cleanC_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.cleanC_some

/-- info: 'SvelteStatic.Pkg15Components02.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.cleanO_bind

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg15Components02.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkArguments

/-- info: 'SvelteStatic.Pkg15Components02.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_storeDiags

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkStores

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkMode

/-- info: 'SvelteStatic.Pkg15Components02.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkBinds

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkAwait

/-- info: 'SvelteStatic.Pkg15Components02.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg15Components02.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_callDiags

/-- info: 'SvelteStatic.Pkg15Components02.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_walk

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkRunes

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkProps

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkAttributeDuplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg15Components02.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg15Components02.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg15Components02.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_dups

/-- info: 'SvelteStatic.Pkg15Components02.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg15Components02.otherDirective_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.otherDirective_iff

/-- info: 'SvelteStatic.Pkg15Components02.sequenceValue_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.sequenceValue_iff

/-- info: 'SvelteStatic.Pkg15Components02.form_beq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.form_beq

/-- info: 'SvelteStatic.Pkg15Components02.isComponentLike_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.isComponentLike_iff

/-- info: 'SvelteStatic.Pkg15Components02.isRegularLike_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.isRegularLike_iff

/-- info: 'SvelteStatic.Pkg15Components02.find_attribute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.find_attribute

/-- info: 'SvelteStatic.Pkg15Components02.isThis_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.isThis_iff

/-- info: 'SvelteStatic.Pkg15Components02.not_isThis' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.not_isThis

/-- info: 'SvelteStatic.Pkg15Components02.not_isThis_of_name' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.not_isThis_of_name

/-- info: 'SvelteStatic.Pkg15Components02.badModifiers_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.badModifiers_iff

/-- info: 'SvelteStatic.Pkg15Components02.mem_ite' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.mem_ite

/-- info: 'SvelteStatic.Pkg15Components02.mem_attrs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.mem_attrs

/-- info: 'SvelteStatic.Pkg15Components02.mem_dirs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.mem_dirs

/-- info: 'SvelteStatic.Pkg15Components02.mem_elementDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.mem_elementDiags_iff

/-- info: 'SvelteStatic.Pkg15Components02.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.mem_base_iff

/-- info: 'SvelteStatic.Pkg15Components02.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.severity_of_watched

/-- info: 'SvelteStatic.Pkg15Components02.mem_checkClassNames_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.mem_checkClassNames_iff

/-- info: 'SvelteStatic.Pkg15Components02.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.mem_check_iff

/-- info: 'SvelteStatic.Pkg15Components02.mem_check_iff_of_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.mem_check_iff_of_mode

/-- info: 'SvelteStatic.Pkg15Components02.component_directive_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.component_directive_invalid

/-- info: 'SvelteStatic.Pkg15Components02.component_items_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.component_items_allowed

/-- info: 'SvelteStatic.Pkg15Components02.component_on_modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.component_on_modifiers

/-- info: 'SvelteStatic.Pkg15Components02.sequence_iff_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.sequence_iff_runes

/-- info: 'SvelteStatic.Pkg15Components02.component_sequence_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.component_sequence_runes

/-- info: 'SvelteStatic.Pkg15Components02.component_sequence_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.component_sequence_rejected

/-- info: 'SvelteStatic.Pkg15Components02.unquoted_iff_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.unquoted_iff_runes

/-- info: 'SvelteStatic.Pkg15Components02.component_unquoted_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.component_unquoted_runes

/-- info: 'SvelteStatic.Pkg15Components02.component_unquoted_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.component_unquoted_rejected

/-- info: 'SvelteStatic.Pkg15Components02.sequence_iff_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.sequence_iff_legacy

/-- info: 'SvelteStatic.Pkg15Components02.attribute_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.attribute_legacy

/-- info: 'SvelteStatic.Pkg15Components02.component_attach_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.component_attach_sequence

/-- info: 'SvelteStatic.Pkg15Components02.component_attach_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.component_attach_rejected

/-- info: 'SvelteStatic.Pkg15Components02.element_attach_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.element_attach_allowed

/-- info: 'SvelteStatic.Pkg15Components02.Examples.not_elemIn_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.Examples.not_elemIn_nil

/-- info: 'SvelteStatic.Pkg15Components02.Examples.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.Examples.single

/-- info: 'SvelteStatic.Pkg15Components02.Examples.inTemplate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.Examples.inTemplate_iff

/-- info: 'SvelteStatic.Pkg15Components02.Examples.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.Examples.distinct

/-- info: 'SvelteStatic.Pkg15Components02.Examples.noClassName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.Examples.noClassName

/-- info: 'SvelteStatic.Pkg15Components02.Examples.seq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.Examples.seq

/-- info: 'SvelteStatic.Pkg15Components02.Examples.dyn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.Examples.dyn_iff

/-- info: 'SvelteStatic.Pkg15Components02.Examples.dyn_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.Examples.dyn_distinct

/-- info: 'SvelteStatic.Pkg15Components02.Examples.seqAttr_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components02.Examples.seqAttr_value
