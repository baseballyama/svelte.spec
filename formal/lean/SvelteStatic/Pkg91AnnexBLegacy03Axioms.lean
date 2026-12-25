/-
  Annex D.3 (SvelteStatic), work package 91-annex-b-legacy-03: the axioms that the theorems of the
  package depend on. The build fails if a theorem depends on anything other than `propext`,
  `Classical.choice` and `Quot.sound`.
-/
import SvelteStatic.Pkg91AnnexBLegacy03Examples

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_nil

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_cons

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_append

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_flatMap

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_map

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_filterMap

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_warn

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanO_none

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanO_some

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanO_map

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_toList_map

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanC_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanC_none

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanC_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanC_some

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanO_bind

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkArguments

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_storeDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkStores

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkBinds

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkAwait

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_callDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_walk

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkRunes

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkMode

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkProps

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkAttributeDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_dups

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_elementDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_fragmentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_fragmentDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.clean_checkTemplate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.clean_checkTemplate

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanX_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanX_nil

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanXO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanXO_none

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanX_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanX_cons

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanXO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanXO_some

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanX_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanX_append

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanX_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanX_flatMap

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanX_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanX_map

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanX_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanX_filterMap

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanX_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanX_warn

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanX_take' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanX_take

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanXO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanXO_map

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanXO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanXO_bind

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx1

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx2

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx3

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx_placementDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx_placementDiag

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx_elementPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx_elementPlacement

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx_textPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx_textPlacement

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx_elementDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx_renderDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx_renderDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx_debugDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx_debugDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx_wordDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx_wordDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx_htmlIgnoreDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx_htmlIgnoreDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx4

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx5

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx6

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx7

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx8

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx9

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx10

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx11

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx12

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx13

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.validateFlat_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.validateFlat_ok

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.checkValue_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.checkValue_ok

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.foldlM_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.foldlM_nil

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cleanA_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cleanA_validate

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.options_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.options_diag

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx_complexDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx_complexDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx_ruleDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx_ruleDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx_nodesDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx_nodesDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.cx_nodeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.cx_nodeDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.rules_watched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.rules_watched

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.severity_of_watched

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.parse_of_watched' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.parse_of_watched

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.mem_base_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.mem_check_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.mem_unified_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.mem_unified_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.own_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.own_label

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.kid_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.kid_sub

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.label_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.label_sub

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.labeled_kid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.labeled_kid

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.sub_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.sub_label

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.label_walked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.label_walked

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.uSt_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.uSt_labels

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.labels_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.labels_covered

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.dollar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.dollar_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.step_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.step_head

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.head_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.head_step

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.walk_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.walk_head

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.analyze_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.analyze_head

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.mem_headSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.mem_headSpans

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.reassignedByExpr_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.reassignedByExpr_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.head_only' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.head_only

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.covered_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.covered_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.runes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.runes_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.legacy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.legacy_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.unusedProps_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.unusedProps_code

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.moduleDependencies_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.moduleDependencies_code

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.checkReported_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.checkReported_other

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.keepW_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.keepW_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.mem_recomputed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.mem_recomputed

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.reported_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.reported_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.mem_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.mem_checkLegacy

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.mem_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.mem_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.placement_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.mem_reactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.mem_reactive

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.js_eq_of_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.js_eq_of_beq

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.js_beq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.js_beq_self

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.nameRefs_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.nameRefs_place

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.nodeFrags_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.nodeFrags_place

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.instance_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.instance_frag

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.stmtRefs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.stmtRefs_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.reactiveRead_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.reactiveRead_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.mem_moduleDependencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.mem_moduleDependencies

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.moduleDependency_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.moduleDependency_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.never_reassigned_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.never_reassigned_quiet

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.mem_declaredProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.mem_declaredProps

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.usesProp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.usesProp_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.unused_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.unused_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.nodup_eraseDups' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.nodup_eraseDups

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.unused_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.unused_once

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.export_not_warned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.export_not_warned

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.accessors_deprecated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.accessors_deprecated_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.immutable_deprecated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.immutable_deprecated_iff

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.relabelL_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.relabelL_map

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.relabel_twice' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.relabel_twice

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.relabelL_twice' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.relabelL_twice

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.full_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.full_append

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.full_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.full_nil

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.walk_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.walk_full

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.walkList_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.walkList_full

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.walkDecls_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.walkDecls_full

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.isThis_relabel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.isThis_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.calleeRune_relabel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.calleeRune_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.creation_relabel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.creation_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.memberName_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.memberName_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ctorField_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ctorField_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ctorFields_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ctorFields_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ctorParams_relabel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ctorParams_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ctorBody_relabel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ctorBody_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.thisTargets_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.thisTargets_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.thisTargetsL_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.thisTargetsL_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.bodyFields_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.bodyFields_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.scan_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.scan_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.classDiags_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.classDiags_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.classRules_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.classRules_full

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.classRules_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.classRules_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.componentErrors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.componentErrors

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.componentErrors_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.componentErrors_relabel

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ordInstance_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ordInstance_cases

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_isModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_isModule

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_instance

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_module

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_items

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_modItems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_modItems

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.map_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.map_flatMap

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.map_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.map_filterMap

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.map_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.map_any

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ordModule_bindings' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ordModule_bindings

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ordInstance_bindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ordInstance_bindings

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_moduleFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_moduleFrame

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_declared

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_implicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_implicit

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_instanceFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_instanceFrame

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_effective

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_moduleEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_moduleEnv

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_topSnippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_topSnippet

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_scopeEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_scopeEnv

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_instanceEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_instanceEnv

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_rune

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_visits

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ordModule_code' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ordModule_code

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ordInstance_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ordInstance_code

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_frags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_frags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_snippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_snippets

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_refs

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_classRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_classRefs

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_candidate

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_free

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_await

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_mode

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_storeSubscription' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_storeSubscription

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_storeSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_storeSub

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_isRune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_isRune

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_inst

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_mod

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.fragDecls_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.fragDecls_ord

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_scriptMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_scriptMap

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_scriptFlat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_scriptFlat

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_attrs

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_attrFlat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_attrFlat

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_storeDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_storeNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_storeNames

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_memberRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_memberRoot

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_bindTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_bindTarget

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_reassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_reassigned

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_assignCode

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_callDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_runeWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_runeWalk

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_runeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_runeDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p1

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_reactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_reactive

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p2

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p3

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p4

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p5

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p6

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p7

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p8

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p9

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p10

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p11

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p12

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p13

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p14

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p15

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.nonReactive_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.nonReactive_only

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p16

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p17

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p18

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.p19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.p19

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_base

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_ignores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_ignores

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_withRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_withRef

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_mkCtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_mkCtx

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.mem_of_filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.mem_of_filter

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.errors_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.errors_only

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.classNames_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.classNames_congr

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.check_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.check_ord

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkCompileOptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkCompileOptions

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkOptionsAttributes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkOptionsAttributes

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkCustomElementProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkCustomElementProps

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkStructure

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkPlacement

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkAutoClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkAutoClosed

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkElements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkElements

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkBindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkBindings

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_stripParens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_stripParens

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkTags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkTags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkCustomRenderer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkCustomRenderer

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkRuneUsage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkRuneUsage

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkTypeScript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkTypeScript

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkBidi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkBidi

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.x_checkIgnoreWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.x_checkIgnoreWords

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_rules

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.checkAll_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.checkAll_ord

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_componentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_componentDiags

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_creation

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ord_tagInvalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ord_tagInvalid

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.full_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.full_ord

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.dollar_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.dollar_mode

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.dollar_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.dollar_visits

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.dollar_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.dollar_refs

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.dollar_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.dollar_ctx

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.no_legacy_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.no_legacy_warning

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.no_corrected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.no_corrected

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.reported_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.reported_ord

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.label_no_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.label_no_error

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.reactive_only_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.reactive_only_instance

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.nested_label_no_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.nested_label_no_error

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.specifier_no_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.specifier_no_error

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.propsFrame_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.propsFrame_lookup

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.resolve_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.resolve_append

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.resolve_withProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.resolve_withProps

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.resolve_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.resolve_chain

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ref_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ref_chain

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.resolve_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.resolve_none

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.resolve_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.resolve_some

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.dollar_props_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.dollar_props_resolves

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.dollar_props_shadowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.dollar_props_shadowed

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.dollar_props_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.dollar_props_module

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.other_names_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.other_names_kept

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.propsRef_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.propsRef_binding

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.template_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.template_chain

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.le_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.le_sum

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.outside_snippet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.outside_snippet

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.exportable_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.exportable_agrees

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.dollar_props_not_exportable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.dollar_props_not_exportable

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.dollar_props_snippet_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.dollar_props_snippet_rejected

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.get_withOption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.get_withOption

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.get_withOption_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.get_withOption_ne

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.findSome_filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.findSome_filter

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.optionAttribute_without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.optionAttribute_without

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.optionAttribute_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.optionAttribute_removed

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.effectiveRunes_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.effectiveRunes_attribute

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.ofCompile_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.ofCompile_with

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.mode_without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.mode_without

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.customElement_without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.customElement_without

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.runes_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.runes_set

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.effectiveBool_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.effectiveBool_set

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.effectiveBool_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.effectiveBool_other

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.view_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.view_attribute

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.attribute_as_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.attribute_as_option

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.flush_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.flush_settled

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.step_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.step_settled

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.run_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.run_settled

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.same_object_immutable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.same_object_immutable

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.same_object_mutable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.same_object_mutable

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.jsSet_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.jsSet_cases

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.set_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.set_shows

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.step_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.step_shows

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.run_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.run_shows

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.find_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.find_key

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.accessor_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.accessor_write

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.no_accessor_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.no_accessor_key

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.legacy_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.legacy_attribute

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.runes_no_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.runes_no_props

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.runes_specifier_is_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.runes_specifier_is_export

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.Examples.legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.Examples.legacy

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.Examples.runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.Examples.runes

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.Examples.fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.Examples.fit

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.Examples.trees_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.Examples.trees_ok

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.Examples.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.Examples.kept

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy03.Examples.not_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy03.Examples.not_covered
