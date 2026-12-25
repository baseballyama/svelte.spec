/-
  Annex D.3 (SvelteStatic), package 10-template-tags-03: the axioms that the theorems of the package depend
  on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteStatic.Pkg10TemplateTags03Examples

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_cons

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_append

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_flatMap

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_map

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_filterMap

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_warn

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanO_none

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanO_some

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanO_map

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_toList_map

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanC_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanC_none

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanC_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanC_some

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanO_bind

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkArguments

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_storeDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkStores

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkBinds

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkMode

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkAwait

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_callDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_walk

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkRunes

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkProps

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkAttributeDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_dups

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.clean_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.clean_elementDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanX_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanX_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanXO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanXO_none

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanX_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanX_cons

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanXO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanXO_some

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanX_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanX_append

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanX_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanX_flatMap

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanX_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanX_map

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanX_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanX_filterMap

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanX_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanX_warn

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanX_take' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanX_take

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanXO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanXO_map

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanXO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanXO_bind

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx1

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx2

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx3

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx_placementDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx_placementDiag

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx_elementPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx_elementPlacement

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx_textPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx_textPlacement

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx_elementDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx_renderDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx_renderDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx_debugDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx_debugDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx_wordDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx_wordDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx_htmlIgnoreDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx_htmlIgnoreDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx4

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx5

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx6

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx7

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx8

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx9

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx10

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx11

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx12

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx13

/-- info: 'SvelteStatic.Pkg10TemplateTags03.validateFlat_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.validateFlat_ok

/-- info: 'SvelteStatic.Pkg10TemplateTags03.checkValue_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.checkValue_ok

/-- info: 'SvelteStatic.Pkg10TemplateTags03.foldlM_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.foldlM_nil

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanA_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanA_validate

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx14

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx_complexDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx_complexDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx_ruleDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx_ruleDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx_nodesDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx_nodesDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cx_nodeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cx_nodeDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cleanX_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cleanX_rules

/-- info: 'SvelteStatic.Pkg10TemplateTags03.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.severity_of_watched

/-- info: 'SvelteStatic.Pkg10TemplateTags03.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.mem_base_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.mem_checkClassNames_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.mem_checkClassNames_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.mem_check_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.mem_unified_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.mem_unified_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.nil

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.cons

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.append

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.flatMap

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.map

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.filterMap

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.warn

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.noneO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.noneO

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.someO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.someO

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.noneC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.noneC

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.someC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.someC

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.mapO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.mapO

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.toListMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.toListMap

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.validateFlat_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.validateFlat_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkValue_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkValue_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.foldlM_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.foldlM_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.validate_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.validate_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkCompileOptions_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkCompileOptions_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.validateTagName_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.validateTagName_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.ite_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.ite_error

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.readCustomElement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.readCustomElement_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkOptionsAttributes_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkOptionsAttributes_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkCustomElementProps_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkCustomElementProps_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkStructure_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkStructure_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkPlacement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkPlacement_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkAutoClosed_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkAutoClosed_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkElements_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkElements_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.validateBindTarget_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.validateBindTarget_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkBindings_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkBindings_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkRuneUsage_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkRuneUsage_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkCustomRenderer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkCustomRenderer_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkTypeScript_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkTypeScript_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkBidi_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkBidi_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.ignoreWordCode_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.ignoreWordCode_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.wordDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.wordDiags_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.checkIgnoreWords_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.checkIgnoreWords_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.complexDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.complexDiags_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.ruleDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.ruleDiags_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.nodesDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.nodesDiags_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.X.nodeDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.X.nodeDiags_clean

/-- info: 'SvelteStatic.Pkg10TemplateTags03.bare_bareExpr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.bare_bareExpr

/-- info: 'SvelteStatic.Pkg10TemplateTags03.Bare.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.Bare.unique

/-- info: 'SvelteStatic.Pkg10TemplateTags03.bare_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.bare_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.core_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.core_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.callOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.callOf_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.callOf_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.callOf_none

/-- info: 'SvelteStatic.Pkg10TemplateTags03.methodCallee_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.methodCallee_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.isSpread_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.isSpread_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.mem_debugArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.mem_debugArguments

/-- info: 'SvelteStatic.Pkg10TemplateTags03.isIdentifier_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.isIdentifier_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.not_method_of_computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.not_method_of_computed

/-- info: 'SvelteStatic.Pkg10TemplateTags03.not_method_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.not_method_of_chain

/-- info: 'SvelteStatic.Pkg10TemplateTags03.not_method_of_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.not_method_of_call

/-- info: 'SvelteStatic.Pkg10TemplateTags03.regular_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.regular_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.constHome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.constHome_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.nodeRule_corrected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.nodeRule_corrected

/-- info: 'SvelteStatic.Pkg10TemplateTags03.other_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.other_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.corrected_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.corrected_error

/-- info: 'SvelteStatic.Pkg10TemplateTags03.corrected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.corrected_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.render_invalid_expression_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.render_invalid_expression_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.render_spread_argument_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.render_spread_argument_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.render_call_apply_bind_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.render_call_apply_bind_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.debug_invalid_arguments_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.debug_invalid_arguments_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.const_placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.const_placement_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.not_home_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.not_home_root

/-- info: 'SvelteStatic.Pkg10TemplateTags03.not_home_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.not_home_element

/-- info: 'SvelteStatic.Pkg10TemplateTags03.not_home_head_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.not_home_head_self

/-- info: 'SvelteStatic.Pkg10TemplateTags03.severity_watchedX' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.severity_watchedX

/-- info: 'SvelteStatic.Pkg10TemplateTags03.exempt_watchedX' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.exempt_watchedX

/-- info: 'SvelteStatic.Pkg10TemplateTags03.unified_tags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.unified_tags_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.visits_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.visits_eq

/-- info: 'SvelteStatic.Pkg10TemplateTags03.inTree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.inTree_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.renderDiags_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.renderDiags_code

/-- info: 'SvelteStatic.Pkg10TemplateTags03.debugDiags_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.debugDiags_code

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cycle_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cycle_code

/-- info: 'SvelteStatic.Pkg10TemplateTags03.const_sequence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.const_sequence_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.parenthesized_initializer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.parenthesized_initializer

/-- info: 'SvelteStatic.Pkg10TemplateTags03.snippet_rest_parameter_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.snippet_rest_parameter_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.mem_tags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.mem_tags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.edge_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.edge_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.tags_of_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.tags_of_names

/-- info: 'SvelteStatic.Pkg10TemplateTags03.names_of_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.names_of_tags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.hasCycle_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.hasCycle_cyclic

/-- info: 'SvelteStatic.Pkg10TemplateTags03.cyclic_nonempty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.cyclic_nonempty

/-- info: 'SvelteStatic.Pkg10TemplateTags03.findSome_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.findSome_first

/-- info: 'SvelteStatic.Pkg10TemplateTags03.const_cycle_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.const_cycle_at_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.const_cycle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.const_cycle_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.spaceAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.spaceAt_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.spaceAfterBrace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.spaceAfterBrace_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.mem_fragmentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.mem_fragmentDiags

/-- info: 'SvelteStatic.Pkg10TemplateTags03.opening_whitespace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.opening_whitespace_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.alone_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.alone_iff

/-- info: 'SvelteStatic.Pkg10TemplateTags03.at_not_space' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.at_not_space

/-- info: 'SvelteStatic.Pkg10TemplateTags03.hash_not_space' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.hash_not_space

/-- info: 'SvelteStatic.Pkg10TemplateTags03.render_opening_whitespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.render_opening_whitespace

/-- info: 'SvelteStatic.Pkg10TemplateTags03.special_opening_whitespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.special_opening_whitespace

/-- info: 'SvelteStatic.Pkg10TemplateTags03.snippet_opening_whitespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.snippet_opening_whitespace

/-- info: 'SvelteStatic.Pkg10TemplateTags03.mem_allNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.mem_allNodes

/-- info: 'SvelteStatic.Pkg10TemplateTags03.aloneAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.aloneAt_sound

/-- info: 'SvelteStatic.Pkg10TemplateTags03.openedWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.openedWith_sound

/-- info: 'SvelteStatic.Pkg10TemplateTags03.Examples.in_snippet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.Examples.in_snippet

/-- info: 'SvelteStatic.Pkg10TemplateTags03.Examples.in_render' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.Examples.in_render

/-- info: 'SvelteStatic.Pkg10TemplateTags03.Examples.frag_snippet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.Examples.frag_snippet

/-- info: 'SvelteStatic.Pkg10TemplateTags03.Examples.in_html' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.Examples.in_html

/-- info: 'SvelteStatic.Pkg10TemplateTags03.Examples.in_const' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.Examples.in_const

/-- info: 'SvelteStatic.Pkg10TemplateTags03.Examples.frag_key' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.Examples.frag_key

/-- info: 'SvelteStatic.Pkg10TemplateTags03.Examples.in_ab' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg10TemplateTags03.Examples.in_ab
