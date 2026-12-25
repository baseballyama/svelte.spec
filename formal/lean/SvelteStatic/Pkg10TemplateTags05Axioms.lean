/-
  Annex D.5 (SvelteStatic), package 10-template-tags-05: the axioms that the theorems of the package depend
  on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteStatic.Pkg10TemplateTags05Examples

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_cons

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_append

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_flatMap

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_map

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_filterMap

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_warn

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanO_none

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanO_some

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanO_map

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_toList_map

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanC_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanC_none

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanC_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanC_some

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanO_bind

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkArguments

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_storeDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkStores

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkBinds

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkMode

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkAwait

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_callDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_walk

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkRunes

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkProps

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkAttributeDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.clean_dups

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanX_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanX_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanXO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanXO_none

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanX_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanX_cons

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanXO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanXO_some

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanX_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanX_append

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanX_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanX_flatMap

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanX_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanX_map

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanX_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanX_filterMap

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanX_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanX_warn

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanX_take' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanX_take

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanXO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanXO_map

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanXO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanXO_bind

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx1

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx2

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx3

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx_placementDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx_placementDiag

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx_elementPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx_elementPlacement

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx_textPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx_textPlacement

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx_elementDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx_renderDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx_renderDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx_debugDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx_debugDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx_wordDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx_wordDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx_htmlIgnoreDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx_htmlIgnoreDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx4

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx5

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx6

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx7

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx8

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx9

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx10

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx11

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx12

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx13

/-- info: 'SvelteStatic.Pkg10TemplateTags05.validateFlat_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.validateFlat_ok

/-- info: 'SvelteStatic.Pkg10TemplateTags05.checkValue_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.checkValue_ok

/-- info: 'SvelteStatic.Pkg10TemplateTags05.foldlM_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.foldlM_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanA_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanA_validate

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx14

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx_complexDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx_complexDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx_ruleDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx_ruleDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx_nodesDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx_nodesDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cx_nodeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cx_nodeDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.cleanX_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.cleanX_rules

/-- info: 'SvelteStatic.Pkg10TemplateTags05.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.severity_of_watched

/-- info: 'SvelteStatic.Pkg10TemplateTags05.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.mem_base_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.mem_checkClassNames_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.mem_checkClassNames_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.mem_check_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.mem_unified_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.mem_unified_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.kind_beq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.kind_beq

/-- info: 'SvelteStatic.Pkg10TemplateTags05.onlyWhiteSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.onlyWhiteSpace_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.conflictContent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.conflictContent_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.mem_snippets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.mem_snippets

/-- info: 'SvelteStatic.Pkg10TemplateTags05.namesProp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.namesProp_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.hasLet_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.hasLet_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.hasChildren_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.hasChildren_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.mem_legacy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.mem_legacy_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.mem_elementDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.mem_elementDiags_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.mem_base_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.mem_base_violation

/-- info: 'SvelteStatic.Pkg10TemplateTags05.check_violation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.check_violation_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.notAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.notAwait

/-- info: 'SvelteStatic.Pkg10TemplateTags05.violation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.violation_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.snippet_conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.snippet_conflict_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.snippet_shadowing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.snippet_shadowing_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.let_conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.let_conflict_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.conflictContent_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.conflictContent_text

/-- info: 'SvelteStatic.Pkg10TemplateTags05.conflictContent_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.conflictContent_element

/-- info: 'SvelteStatic.Pkg10TemplateTags05.conflictContent_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.conflictContent_tag

/-- info: 'SvelteStatic.Pkg10TemplateTags05.namesProp_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.namesProp_filter

/-- info: 'SvelteStatic.Pkg10TemplateTags05.check_legacy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.check_legacy_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.legacy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.legacy_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.legacy_accepted_unmarked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.legacy_accepted_unmarked

/-- info: 'SvelteStatic.Pkg10TemplateTags05.legacy_accepted_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.legacy_accepted_runes

/-- info: 'SvelteStatic.Pkg10TemplateTags05.InInitializer.at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.InInitializer.at

/-- info: 'SvelteStatic.Pkg10TemplateTags05.suspending_template' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.suspending_template

/-- info: 'SvelteStatic.Pkg10TemplateTags05.declaration_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.declaration_source

/-- info: 'SvelteStatic.Pkg10TemplateTags05.await_option_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.await_option_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.await_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.await_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.sw_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.sw_ctx

/-- info: 'SvelteStatic.Pkg10TemplateTags05.swList_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.swList_ctx

/-- info: 'SvelteStatic.Pkg10TemplateTags05.swStmts_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.swStmts_ctx

/-- info: 'SvelteStatic.Pkg10TemplateTags05.swDecls_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.swDecls_ctx

/-- info: 'SvelteStatic.Pkg10TemplateTags05.quiet_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.quiet_other

/-- info: 'SvelteStatic.Pkg10TemplateTags05.quiet_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.quiet_init

/-- info: 'SvelteStatic.Pkg10TemplateTags05.Quiet.here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.Quiet.here

/-- info: 'SvelteStatic.Pkg10TemplateTags05.sw_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.sw_quiet

/-- info: 'SvelteStatic.Pkg10TemplateTags05.sw_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.sw_core

/-- info: 'SvelteStatic.Pkg10TemplateTags05.sw_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.sw_parent

/-- info: 'SvelteStatic.Pkg10TemplateTags05.keypath_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.keypath_suffix

/-- info: 'SvelteStatic.Pkg10TemplateTags05.keypath_prev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.keypath_prev

/-- info: 'SvelteStatic.Pkg10TemplateTags05.chain_suffix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.chain_suffix

/-- info: 'SvelteStatic.Pkg10TemplateTags05.chain_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.chain_path

/-- info: 'SvelteStatic.Pkg10TemplateTags05.chain_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.chain_call

/-- info: 'SvelteStatic.Pkg10TemplateTags05.path_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.path_site

/-- info: 'SvelteStatic.Pkg10TemplateTags05.swDecls_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.swDecls_core

/-- info: 'SvelteStatic.Pkg10TemplateTags05.init_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.init_sub

/-- info: 'SvelteStatic.Pkg10TemplateTags05.ok_of_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.ok_of_checkRunes

/-- info: 'SvelteStatic.Pkg10TemplateTags05.ruleSites_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.ruleSites_core

/-- info: 'SvelteStatic.Pkg10TemplateTags05.ruleSites_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.ruleSites_site

/-- info: 'SvelteStatic.Pkg10TemplateTags05.nodup_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.nodup_frag

/-- info: 'SvelteStatic.Pkg10TemplateTags05.ruleSites_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.ruleSites_nodup

/-- info: 'SvelteStatic.Pkg10TemplateTags05.isRune_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.isRune_core

/-- info: 'SvelteStatic.Pkg10TemplateTags05.mem_ruleDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.mem_ruleDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.codesG_keypath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.codesG_keypath

/-- info: 'SvelteStatic.Pkg10TemplateTags05.codesG_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.codesG_congr

/-- info: 'SvelteStatic.Pkg10TemplateTags05.placement_reported' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.placement_reported

/-- info: 'SvelteStatic.Pkg10TemplateTags05.oneG_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.oneG_plain

/-- info: 'SvelteStatic.Pkg10TemplateTags05.ConstInit.sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.ConstInit.sites

/-- info: 'SvelteStatic.Pkg10TemplateTags05.DeclInit.sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.DeclInit.sites

/-- info: 'SvelteStatic.Pkg10TemplateTags05.ScriptInit.sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.ScriptInit.sites

/-- info: 'SvelteStatic.Pkg10TemplateTags05.CallOf.site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.CallOf.site

/-- info: 'SvelteStatic.Pkg10TemplateTags05.StateLike.preds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.StateLike.preds

/-- info: 'SvelteStatic.Pkg10TemplateTags05.NoSpread.not_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.NoSpread.not_mem

/-- info: 'SvelteStatic.Pkg10TemplateTags05.reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.reported

/-- info: 'SvelteStatic.Pkg10TemplateTags05.const_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.const_rejected

/-- info: 'SvelteStatic.Pkg10TemplateTags05.decl_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.decl_rejected

/-- info: 'SvelteStatic.Pkg10TemplateTags05.decl_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.decl_accepted

/-- info: 'SvelteStatic.Pkg10TemplateTags05.decl_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.decl_nested

/-- info: 'SvelteStatic.Pkg10TemplateTags05.same_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.same_codes

/-- info: 'SvelteStatic.Pkg10TemplateTags05.RefIn.site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.RefIn.site

/-- info: 'SvelteStatic.Pkg10TemplateTags05.sub_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.sub_nodup

/-- info: 'SvelteStatic.Pkg10TemplateTags05.init_sublist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.init_sublist

/-- info: 'SvelteStatic.Pkg10TemplateTags05.same_diags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.same_diags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.const_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.const_same

/-- info: 'SvelteStatic.Pkg10TemplateTags05.decl_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.decl_same

/-- info: 'SvelteStatic.Pkg10TemplateTags05.free_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.free_accepted

/-- info: 'SvelteStatic.Pkg10TemplateTags05.const_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.const_component

/-- info: 'SvelteStatic.Pkg10TemplateTags05.decl_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.decl_component

/-- info: 'SvelteStatic.Pkg10TemplateTags05.script_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.script_component

/-- info: 'SvelteStatic.Pkg10TemplateTags05.mem_fragPlaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.mem_fragPlaces

/-- info: 'SvelteStatic.Pkg10TemplateTags05.nodeAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.nodeAt_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.jsFrags_role' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.jsFrags_role

/-- info: 'SvelteStatic.Pkg10TemplateTags05.optFrags_role' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.optFrags_role

/-- info: 'SvelteStatic.Pkg10TemplateTags05.valueFrags_role' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.valueFrags_role

/-- info: 'SvelteStatic.Pkg10TemplateTags05.other_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.other_of

/-- info: 'SvelteStatic.Pkg10TemplateTags05.itemFrags_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.itemFrags_other

/-- info: 'SvelteStatic.Pkg10TemplateTags05.letFrags_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.letFrags_other

/-- info: 'SvelteStatic.Pkg10TemplateTags05.ownFrags_tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.ownFrags_tag

/-- info: 'SvelteStatic.Pkg10TemplateTags05.mem_frags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.mem_frags

/-- info: 'SvelteStatic.Pkg10TemplateTags05.moduleFrags_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.moduleFrags_shape

/-- info: 'SvelteStatic.Pkg10TemplateTags05.instanceFrags_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.instanceFrags_shape

/-- info: 'SvelteStatic.Pkg10TemplateTags05.nodeT_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.nodeT_tag

/-- info: 'SvelteStatic.Pkg10TemplateTags05.declTag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.declTag_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.constInit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.constInit_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.jsFrags_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.jsFrags_shape

/-- info: 'SvelteStatic.Pkg10TemplateTags05.InTagOf.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.InTagOf.mem

/-- info: 'SvelteStatic.Pkg10TemplateTags05.nodeT_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.nodeT_shape

/-- info: 'SvelteStatic.Pkg10TemplateTags05.not_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.not_both

/-- info: 'SvelteStatic.Pkg10TemplateTags05.TagBinding.declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.TagBinding.declared

/-- info: 'SvelteStatic.Pkg10TemplateTags05.okPlaces_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.okPlaces_eq

/-- info: 'SvelteStatic.Pkg10TemplateTags05.ok_of_checkLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.ok_of_checkLocal

/-- info: 'SvelteStatic.Pkg10TemplateTags05.tagRead_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.tagRead_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.place_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.place_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.referenced_locally_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.referenced_locally_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags05.instance_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.instance_no_warning

/-- info: 'SvelteStatic.Pkg10TemplateTags05.Tagged.items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.Tagged.items

/-- info: 'SvelteStatic.Pkg10TemplateTags05.Tagged.binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.Tagged.binds

/-- info: 'SvelteStatic.Pkg10TemplateTags05.Tagged.renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.Tagged.renders

/-- info: 'SvelteStatic.Pkg10TemplateTags05.Tagged.attributes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.Tagged.attributes

/-- info: 'SvelteStatic.Pkg10TemplateTags05.inst_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.inst_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.mod_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.mod_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.module_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.module_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.declared_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.declared_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.instance_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.instance_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.dollar_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.dollar_false

/-- info: 'SvelteStatic.Pkg10TemplateTags05.stores_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.stores_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.class_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.class_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.duplicates_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.duplicates_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.dollarNames_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.dollarNames_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.globals_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.globals_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.arguments_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.arguments_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.checkStores_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.checkStores_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.dollarSnippets_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.dollarSnippets_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.importsExports_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.importsExports_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.checkMode_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.checkMode_mem

/-- info: 'SvelteStatic.Pkg10TemplateTags05.binds_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.binds_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.checkBinds_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.checkBinds_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.checkAwait_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.checkAwait_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.checkRunes_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.checkRunes_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.checkProps_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.checkProps_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.assignments_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.assignments_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.scriptWarnings_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.scriptWarnings_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.nonReactive_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.nonReactive_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.checkLegacy_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.checkLegacy_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.attributes_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.attributes_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.tagged_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.tagged_template

/-- info: 'SvelteStatic.Pkg10TemplateTags05.severity_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.severity_warn

/-- info: 'SvelteStatic.Pkg10TemplateTags05.attr_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.attr_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.attr_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.attr_none

/-- info: 'SvelteStatic.Pkg10TemplateTags05.container_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.container_errors

/-- info: 'SvelteStatic.Pkg10TemplateTags05.space_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.space_none

/-- info: 'SvelteStatic.Pkg10TemplateTags05.fragment_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.fragment_errors

/-- info: 'SvelteStatic.Pkg10TemplateTags05.wide_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.wide_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags05.placement_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.placement_errors

/-- info: 'SvelteStatic.Pkg10TemplateTags05.placement_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.placement_accepted

/-- info: 'SvelteStatic.Pkg10TemplateTags05.containerB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.containerB_sound

/-- info: 'SvelteStatic.Pkg10TemplateTags05.noSpaceB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.noSpaceB_sound

/-- info: 'SvelteStatic.Pkg10TemplateTags05.allowedB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.allowedB_sound

/-- info: 'SvelteStatic.Pkg10TemplateTags05.taggedB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.taggedB_sound

/-- info: 'SvelteStatic.Pkg10TemplateTags05.title_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.title_rejects

/-- info: 'SvelteStatic.Pkg10TemplateTags05.title_rejects_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.title_rejects_any

/-- info: 'SvelteStatic.Pkg10TemplateTags05.textarea_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.textarea_content

/-- info: 'SvelteStatic.Pkg10TemplateTags05.textarea_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.textarea_error

/-- info: 'SvelteStatic.Pkg10TemplateTags05.inspect_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.inspect_accepted

/-- info: 'SvelteStatic.Pkg10TemplateTags05.plainChildren_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.plainChildren_sound

/-- info: 'SvelteStatic.Pkg10TemplateTags05.thisB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags05.thisB_sound
