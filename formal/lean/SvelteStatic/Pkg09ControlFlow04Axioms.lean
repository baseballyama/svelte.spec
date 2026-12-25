/-
  Annex D.3 (SvelteStatic), package 09-control-flow-04: the axioms that the theorems of the package depend
  on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteStatic.Pkg09ControlFlow04Examples

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_nil

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_cons

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_append

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_flatMap

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_map

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_filterMap

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_warn

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanO_none

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanO_some

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanO_map

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_toList_map

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanC_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanC_none

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanC_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanC_some

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanO_bind

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkArguments

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_storeDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkStores

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkBinds

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkMode

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkAwait

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_callDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_walk

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkRunes

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkProps

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkAttributeDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_dups

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clean_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clean_elementDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanX_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanX_nil

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanXO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanXO_none

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanX_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanX_cons

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanXO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanXO_some

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanX_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanX_append

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanX_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanX_flatMap

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanX_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanX_map

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanX_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanX_filterMap

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanX_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanX_warn

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanX_take' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanX_take

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanXO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanXO_map

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanXO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanXO_bind

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx1

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx2

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx3

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx_placementDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx_placementDiag

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx_elementPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx_elementPlacement

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx_textPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx_textPlacement

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx_elementDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx_renderDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx_renderDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx_debugDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx_debugDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx_wordDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx_wordDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx_htmlIgnoreDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx_htmlIgnoreDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx4

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx5

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx6

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx7

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx8

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx9

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx10

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx11

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx12

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx13

/-- info: 'SvelteStatic.Pkg09ControlFlow04.validateFlat_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.validateFlat_ok

/-- info: 'SvelteStatic.Pkg09ControlFlow04.checkValue_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.checkValue_ok

/-- info: 'SvelteStatic.Pkg09ControlFlow04.foldlM_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.foldlM_nil

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanA_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanA_validate

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx14

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx_complexDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx_complexDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx_ruleDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx_ruleDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx_nodesDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx_nodesDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cx_nodeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cx_nodeDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.cleanX_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.cleanX_rules

/-- info: 'SvelteStatic.Pkg09ControlFlow04.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.mem_base_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.mem_checkClassNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.mem_checkClassNames

/-- info: 'SvelteStatic.Pkg09ControlFlow04.mem_check_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.mem_check_error

/-- info: 'SvelteStatic.Pkg09ControlFlow04.mem_check_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.mem_check_empty

/-- info: 'SvelteStatic.Pkg09ControlFlow04.mem_unified_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.mem_unified_empty

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_nil

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_cons

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_append

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_flatMap

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_map

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_filterMap

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_warn

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.cleanO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.cleanO_none

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.cleanO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.cleanO_some

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.cleanO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.cleanO_map

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_toList_map

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.cleanC_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.cleanC_none

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.cleanC_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.cleanC_some

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.cleanO_bind

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkArguments

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_storeDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkStores

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkBinds

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkMode

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkAwait

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkProps

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkAttributeDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_dups

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_elementDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_fragmentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_fragmentDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkTemplate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.clean_checkTemplate

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.runeDiags_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.runeDiags_span

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Placement.mem_check_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Placement.mem_check_context

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.nil

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.cons

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.append

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.flatMap

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.map

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.filterMap

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.warn

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.noneO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.noneO

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.someO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.someO

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.noneC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.noneC

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.someC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.someC

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.mapO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.mapO

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.toListMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.toListMap

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.validateFlat_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.validateFlat_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkValue_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkValue_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.foldlM_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.foldlM_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.validate_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.validate_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkCompileOptions_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkCompileOptions_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.validateTagName_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.validateTagName_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.ite_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.ite_error

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.readCustomElement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.readCustomElement_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkOptionsAttributes_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkOptionsAttributes_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkCustomElementProps_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkCustomElementProps_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkStructure_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkStructure_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkPlacement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkPlacement_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkAutoClosed_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkAutoClosed_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkElements_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkElements_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.validateBindTarget_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.validateBindTarget_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.renderDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.renderDiags_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.debugDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.debugDiags_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkTags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkTags_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkRuneUsage_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkRuneUsage_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkCustomRenderer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkCustomRenderer_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkTypeScript_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkTypeScript_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkBidi_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkBidi_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.ignoreWordCode_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.ignoreWordCode_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.wordDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.wordDiags_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.checkIgnoreWords_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.checkIgnoreWords_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.complexDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.complexDiags_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.ruleDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.ruleDiags_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.nodesDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.nodesDiags_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.X.nodeDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.X.nodeDiags_clean

/-- info: 'SvelteStatic.Pkg09ControlFlow04.unified_rest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.unified_rest_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Inside.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Inside.snoc

/-- info: 'SvelteStatic.Pkg09ControlFlow04.place_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.place_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.opened_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.opened_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.opened_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.opened_clause

/-- info: 'SvelteStatic.Pkg09ControlFlow04.known_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.known_step

/-- info: 'SvelteStatic.Pkg09ControlFlow04.opens_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.opens_lt

/-- info: 'SvelteStatic.Pkg09ControlFlow04.visit_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.visit_inside

/-- info: 'SvelteStatic.Pkg09ControlFlow04.inside_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.inside_visit

/-- info: 'SvelteStatic.Pkg09ControlFlow04.visit_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.visit_place

/-- info: 'SvelteStatic.Pkg09ControlFlow04.place_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.place_visit

/-- info: 'SvelteStatic.Pkg09ControlFlow04.occurs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.occurs_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.place_inTemplate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.place_inTemplate

/-- info: 'SvelteStatic.Pkg09ControlFlow04.inTemplate_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.inTemplate_place

/-- info: 'SvelteStatic.Pkg09ControlFlow04.spaceAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.spaceAt_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.spaceAfterBrace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.spaceAfterBrace_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.mem_zipIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.mem_zipIdx

/-- info: 'SvelteStatic.Pkg09ControlFlow04.mem_fragmentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.mem_fragmentDiags

/-- info: 'SvelteStatic.Pkg09ControlFlow04.mem_fragmentDiags_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.mem_fragmentDiags_key

/-- info: 'SvelteStatic.Pkg09ControlFlow04.mem_fragmentDiags_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.mem_fragmentDiags_empty

/-- info: 'SvelteStatic.Pkg09ControlFlow04.runes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.runes_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.unified_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.unified_error

/-- info: 'SvelteStatic.Pkg09ControlFlow04.opening_whitespace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.opening_whitespace_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.alone_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.alone_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.hash_not_space' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.hash_not_space

/-- info: 'SvelteStatic.Pkg09ControlFlow04.colon_not_space' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.colon_not_space

/-- info: 'SvelteStatic.Pkg09ControlFlow04.if_opening_whitespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.if_opening_whitespace

/-- info: 'SvelteStatic.Pkg09ControlFlow04.each_opening_whitespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.each_opening_whitespace

/-- info: 'SvelteStatic.Pkg09ControlFlow04.key_opening_whitespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.key_opening_whitespace

/-- info: 'SvelteStatic.Pkg09ControlFlow04.await_opening_whitespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.await_opening_whitespace

/-- info: 'SvelteStatic.Pkg09ControlFlow04.clauseFragment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.clauseFragment_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.block_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.block_empty

/-- info: 'SvelteStatic.Pkg09ControlFlow04.white_space_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.white_space_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.referenceName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.referenceName_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.keyed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.keyed_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.key_without_as' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.key_without_as

/-- info: 'SvelteStatic.Pkg09ControlFlow04.identifierPattern_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.identifierPattern_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.context_rune_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.context_rune_name

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Sees.resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Sees.resolve

/-- info: 'SvelteStatic.Pkg09ControlFlow04.declares_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.declares_form

/-- info: 'SvelteStatic.Pkg09ControlFlow04.letBindings_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.letBindings_form

/-- info: 'SvelteStatic.Pkg09ControlFlow04.opens_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.opens_item

/-- info: 'SvelteStatic.Pkg09ControlFlow04.script_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.script_item

/-- info: 'SvelteStatic.Pkg09ControlFlow04.scope_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.scope_item

/-- info: 'SvelteStatic.Pkg09ControlFlow04.site_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.site_scope

/-- info: 'SvelteStatic.Pkg09ControlFlow04.script_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.script_scope

/-- info: 'SvelteStatic.Pkg09ControlFlow04.scoped_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.scoped_item

/-- info: 'SvelteStatic.Pkg09ControlFlow04.site_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.site_item

/-- info: 'SvelteStatic.Pkg09ControlFlow04.ItemOf.resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.ItemOf.resolve

/-- info: 'SvelteStatic.Pkg09ControlFlow04.assignments_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.assignments_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.assignCode_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.assignCode_item

/-- info: 'SvelteStatic.Pkg09ControlFlow04.noDuplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.noDuplicate_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.each_item_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.each_item_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.bind_member_no_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.bind_member_no_site

/-- info: 'SvelteStatic.Pkg09ControlFlow04.constant_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.constant_site

/-- info: 'SvelteStatic.Pkg09ControlFlow04.each_index_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.each_index_constant

/-- info: 'SvelteStatic.Pkg09ControlFlow04.await_value_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.await_value_constant

/-- info: 'SvelteStatic.Pkg09ControlFlow04.inside_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.inside_scope

/-- info: 'SvelteStatic.Pkg09ControlFlow04.each_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.each_scope

/-- info: 'SvelteStatic.Pkg09ControlFlow04.each_binding_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.each_binding_scope

/-- info: 'SvelteStatic.Pkg09ControlFlow04.each_only_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.each_only_below

/-- info: 'SvelteStatic.Pkg09ControlFlow04.each_only_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.each_only_inside

/-- info: 'SvelteStatic.Pkg09ControlFlow04.script_not_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.script_not_each

/-- info: 'SvelteStatic.Pkg09ControlFlow04.await_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.await_scope

/-- info: 'SvelteStatic.Pkg09ControlFlow04.mem_restIdsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.mem_restIdsL

/-- info: 'SvelteStatic.Pkg09ControlFlow04.restBound_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.restBound_of_mem

/-- info: 'SvelteStatic.Pkg09ControlFlow04.restIds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.restIds_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.mem_restsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.mem_restsOf

/-- info: 'SvelteStatic.Pkg09ControlFlow04.withRests_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.withRests_ctx

/-- info: 'SvelteStatic.Pkg09ControlFlow04.bindTarget_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.bindTarget_ident

/-- info: 'SvelteStatic.Pkg09ControlFlow04.bindTarget_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.bindTarget_member

/-- info: 'SvelteStatic.Pkg09ControlFlow04.nodeIgnores_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.nodeIgnores_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.restRoot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.restRoot_iff

/-- info: 'SvelteStatic.Pkg09ControlFlow04.each_bind_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.each_bind_rest

/-- info: 'SvelteStatic.Pkg09ControlFlow04.mem_allNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.mem_allNodes

/-- info: 'SvelteStatic.Pkg09ControlFlow04.noClassAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.noClassAt_sound

/-- info: 'SvelteStatic.Pkg09ControlFlow04.noClassNames_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.noClassNames_sound

/-- info: 'SvelteStatic.Pkg09ControlFlow04.noNameAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.noNameAt_sound

/-- info: 'SvelteStatic.Pkg09ControlFlow04.aloneAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.aloneAt_sound

/-- info: 'SvelteStatic.Pkg09ControlFlow04.openedWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.openedWith_sound

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.mode_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.mode_runes

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.mode_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.mode_legacy

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.top

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.mode2_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.mode2_runes

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.mode2_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.mode2_legacy

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.bound_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.bound_r

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.bound_o' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.bound_o

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.bound_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.bound_v

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.noDup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.noDup

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.distinct

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.at1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.at1

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.at2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.at2

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.at3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.at3

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.sees_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.sees_self

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.bindAt1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.bindAt1

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.bindAt2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.bindAt2

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.bindAt3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.bindAt3

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.ref_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.ref_ident

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.rest_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.rest_r

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.place1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.place1

/-- info: 'SvelteStatic.Pkg09ControlFlow04.Examples.not_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg09ControlFlow04.Examples.not_ignored
