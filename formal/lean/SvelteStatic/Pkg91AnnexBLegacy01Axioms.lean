/-
  Annex D.7, work package 91-annex-b-legacy-01: the axioms that the theorems of the package depend
  on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteStatic.ScopedCommand
import SvelteStatic.Pkg91AnnexBLegacy01Source
import SvelteStatic.Pkg91AnnexBLegacy01Scope
import SvelteStatic.Pkg91AnnexBLegacy01Runtime

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_cons
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_append
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_flatMap
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_map
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_filterMap
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_warn
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.cleanO_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.cleanO_none
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.cleanO_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.cleanO_some
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.cleanO_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.cleanO_map
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_toList_map
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.cleanC_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.cleanC_none
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.cleanC_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.cleanC_some
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.cleanO_bind
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkDuplicates
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.cleanC_checkDeclaredName
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkDollarNames
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkGlobalRefs
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkArguments
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_storeDiags
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkStores
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkDollarSnippets
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkImportsExports
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkMode
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.cleanC_assignCode
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkBinds
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkAwait
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.cleanC_placementCode
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_callDiags
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_walk
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkRunes
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkProps
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkAssignments
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkScriptWarnings
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkNonReactive
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkLegacy
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkAttributeDuplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkAttributeDuplicates
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_checkComponentWide
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.kind_beq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.kind_beq
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.invalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.invalid_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.unknown_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.unknown_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.conflict_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.name_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.name_empty
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.hasLet_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.hasLet_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_warn
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_directiveDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_directiveDiags_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.clean_dups
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.host_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.host_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_legacyElementDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_legacyElementDiags_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_elementDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_elementDiags_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_base_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.severity_of_watched
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_checkClassNames_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_checkClassNames_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.Reported.error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.Reported.error
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.inTemplate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.inTemplate_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.options_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.options_span
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_check_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_check_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_check_of
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.missing_name_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.missing_name_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.missing_name_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.missing_name_rejected
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.invalid_value_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.invalid_value_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.invalid_value_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.invalid_value_rejected
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.contains_text_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.contains_text_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.on_modifier_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.on_modifier_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.on_modifier_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.on_modifier_host
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.on_passive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.on_passive_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.on_component_modifier_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.on_component_modifier_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.svelte_component_directive_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.svelte_component_directive_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.on_deprecated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.on_deprecated_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.on_deprecated_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.on_deprecated_each
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.on_deprecated_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.on_deprecated_never
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_placement_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_placement_forms' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_placement_forms
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_placement_own_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_placement_own_codes
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_placement_title' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_placement_title
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.options_directive_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.options_directive_rejected
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.filterMap_skip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.filterMap_skip
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.findSome_skip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.findSome_skip
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.any_skip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.any_skip
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.filter_skip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.filter_skip
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_filterMap_insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_filterMap_insert
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_flatMap_insert' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_flatMap_insert
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_append_adds' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_append_adds
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.adds_nothing' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.adds_nothing
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_directiveDiags_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_directiveDiags_adds
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.legacy_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.legacy_adds
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.adds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.adds_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.adds
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.form_title' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.form_title
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.form_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.form_slot
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.on_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.on_adds
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_adds
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.LetError.severity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.LetError.severity
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.OnError.severity' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.OnError.severity
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.starts_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.starts_of
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.starts_dd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.starts_dd
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.base_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.base_rune
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.flatMap_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.flatMap_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.filterMap_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.filterMap_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.filter_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.filter_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.inst_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.inst_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mod_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mod_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.module_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.module_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.declared_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.declared_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.instance_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.instance_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.binds_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.binds_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.dollar_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.dollar_false
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.stores_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.stores_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.class_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.class_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.duplicates_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.duplicates_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.dollarNames_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.dollarNames_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.globals_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.globals_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.arguments_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.arguments_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.checkStores_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.checkStores_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.dollarSnippets_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.dollarSnippets_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.importsExports_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.importsExports_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.checkMode_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.checkMode_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.checkBinds_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.checkBinds_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.checkAwait_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.checkAwait_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.checkRunes_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.checkRunes_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.checkProps_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.checkProps_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.assignments_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.assignments_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.scriptWarnings_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.scriptWarnings_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.nonReactive_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.nonReactive_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.checkLegacy_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.checkLegacy_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.attributes_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.attributes_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.quiet_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.quiet_template
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.site_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.site_visit
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.attrFrags_js' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.attrFrags_js
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.site_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.site_frag
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.site_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.site_ref
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.site_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.site_quiet
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.site_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.site_wide
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.site_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.site_diag
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.site_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.site_error
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.visit_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.visit_exists
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.on_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.on_check
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_check
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.on_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.on_accepted
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_accepted
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_no_warning
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.Bare.children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.Bare.children
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.warn_severity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.warn_severity
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.form_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.form_eq
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.root_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.root_eq
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.if_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.if_eq
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.dups_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.dups_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.bare_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.bare_accepted
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.Bare.attributes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.Bare.attributes
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.Bare.name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.Bare.name
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.Bare.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.Bare.split
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.bare_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.bare_plain
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.bare_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.bare_events
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.bare_with' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.bare_with
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.on_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.on_listed
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_listed
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.content_of_elemIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.content_of_elemIn
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.content_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.content_visit
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.letBindings_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.letBindings_form
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.declares_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.declares_mem
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.nodeFrags_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.nodeFrags_place
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.bindsName_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.bindsName_target
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.first_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.first_C
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.plain_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.plain_bare
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.on_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.on_source
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_source
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mapM_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mapM_some
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.destructure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.destructure_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.bindLet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.bindLet_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_letsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_letsOf
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.lookup_mem
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mapM_each' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mapM_each
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.contentText_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.contentText_shows
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.lets_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.lets_work
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.lets_modes_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.lets_modes_agree

/-! ## Pkg91AnnexBLegacy01Scope.lean -/

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.assignCode_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.assignCode_scope

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.assignDiags_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.assignDiags_scope

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.checkLets_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.checkLets_other

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_assignDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_assignDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.contains_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.contains_slot

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.componentForm_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.componentForm_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.slotless_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.slotless_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.slotEnv_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.slotEnv_head

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.tagLets_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.tagLets_form

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.resolve_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.resolve_tag

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_resolves_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_resolves_content

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_resolves_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_resolves_tag

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_hidden

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_not_in_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_not_in_tag

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_assign_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_assign_rejected

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.mem_templateRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.mem_templateRefs

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_assign_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_assign_content

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.attrFrags_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.attrFrags_code

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_assign_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_assign_tag

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_bind_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_bind_rejected

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_bind_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_bind_content

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.let_bind_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.let_bind_tag

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.site_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.site_scoped

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.same_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.same_errors

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.ons_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.ons_accepted

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.lets_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.lets_accepted

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.isDefaultText_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.isDefaultText_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy01.namedSlot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy01.namedSlot_iff

/-- info: 'SvelteStatic.mem_checkScoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.mem_checkScoped

/-- info: 'SvelteStatic.checkScoped_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.checkScoped_other

/-- info: 'SvelteStatic.checkAllScoped_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.checkAllScoped_other
