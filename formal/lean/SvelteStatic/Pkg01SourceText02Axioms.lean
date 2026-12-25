/-
  Annex D.3 (SvelteStatic): axiom audit of the package 01-source-text-02, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  the modules `Pkg01SourceText02*.lean` is listed here, module by module, in file order.
-/

import SvelteStatic.Pkg01SourceText02Command
import SvelteStatic.Pkg01SourceText02Examples

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_nil

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_cons

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_append

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_flatMap

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_map

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_filterMap

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_warn

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanO_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanO_none

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanO_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanO_some

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanO_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanO_map

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_toList_map

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanC_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanC_none

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanC_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanC_some

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanO_bind

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkArguments

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_storeDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkStores

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkBinds

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkProps

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkAttributeDuplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_dups

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_elementDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_fragmentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_fragmentDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.clean_checkTemplate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.clean_checkTemplate

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanX_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanX_nil

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanXO_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanXO_none

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanX_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanX_cons

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanXO_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanXO_some

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanX_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanX_append

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanX_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanX_flatMap

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanX_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanX_map

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanX_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanX_filterMap

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanX_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanX_warn

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanX_take' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanX_take

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanXO_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanXO_map

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanXO_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanXO_bind

/-- info: 'SvelteStatic.Pkg01SourceText02.cx1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx1

/-- info: 'SvelteStatic.Pkg01SourceText02.cx2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx2

/-- info: 'SvelteStatic.Pkg01SourceText02.cx3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx3

/-- info: 'SvelteStatic.Pkg01SourceText02.cx_placementDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx_placementDiag

/-- info: 'SvelteStatic.Pkg01SourceText02.cx_elementPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx_elementPlacement

/-- info: 'SvelteStatic.Pkg01SourceText02.cx_textPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx_textPlacement

/-- info: 'SvelteStatic.Pkg01SourceText02.cx_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx_elementDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.cx_renderDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx_renderDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.cx_debugDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx_debugDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.cx_wordDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx_wordDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.cx_htmlIgnoreDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx_htmlIgnoreDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.cx4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx4

/-- info: 'SvelteStatic.Pkg01SourceText02.cx5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx5

/-- info: 'SvelteStatic.Pkg01SourceText02.cx6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx6

/-- info: 'SvelteStatic.Pkg01SourceText02.cx7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx7

/-- info: 'SvelteStatic.Pkg01SourceText02.cx8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx8

/-- info: 'SvelteStatic.Pkg01SourceText02.cx9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx9

/-- info: 'SvelteStatic.Pkg01SourceText02.cx10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx10

/-- info: 'SvelteStatic.Pkg01SourceText02.cx11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx11

/-- info: 'SvelteStatic.Pkg01SourceText02.cx12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx12

/-- info: 'SvelteStatic.Pkg01SourceText02.cx13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx13

/-- info: 'SvelteStatic.Pkg01SourceText02.validateFlat_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.validateFlat_ok

/-- info: 'SvelteStatic.Pkg01SourceText02.checkValue_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.checkValue_ok

/-- info: 'SvelteStatic.Pkg01SourceText02.foldlM_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.foldlM_nil

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanA_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanA_validate

/-- info: 'SvelteStatic.Pkg01SourceText02.cx14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx14

/-- info: 'SvelteStatic.Pkg01SourceText02.cx_complexDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx_complexDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.cx_ruleDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx_ruleDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.cx_nodesDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx_nodesDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.cx_nodeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cx_nodeDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.cleanX_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cleanX_rules

/-- info: 'SvelteStatic.Pkg01SourceText02.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.severity_of_watched

/-- info: 'SvelteStatic.Pkg01SourceText02.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.mem_base_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.mem_checkClassNames_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.mem_checkClassNames_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.mem_check_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.mem_unified_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.mem_unified_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.mem_forHere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.mem_forHere

/-- info: 'SvelteStatic.Pkg01SourceText02.mem_forSpans_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.mem_forSpans_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.own_forAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.own_forAwait

/-- info: 'SvelteStatic.Pkg01SourceText02.fns_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.fns_suffix

/-- info: 'SvelteStatic.Pkg01SourceText02.recorded_forAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.recorded_forAwait

/-- info: 'SvelteStatic.Pkg01SourceText02.forAwait_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.forAwait_recorded

/-- info: 'SvelteStatic.Pkg01SourceText02.forInOf_kid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.forInOf_kid

/-- info: 'SvelteStatic.Pkg01SourceText02.forOk_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.forOk_sub

/-- info: 'SvelteStatic.Pkg01SourceText02.forOk_params' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.forOk_params

/-- info: 'SvelteStatic.Pkg01SourceText02.forOk_static' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.forOk_static

/-- info: 'SvelteStatic.Pkg01SourceText02.kids_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.kids_sub

/-- info: 'SvelteStatic.Pkg01SourceText02.forK_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.forK_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.for_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.for_in

/-- info: 'SvelteStatic.Pkg01SourceText02.recorded_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.recorded_sub

/-- info: 'SvelteStatic.Pkg01SourceText02.recorded_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.recorded_pos

/-- info: 'SvelteStatic.Pkg01SourceText02.uSt_forAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.uSt_forAwait

/-- info: 'SvelteStatic.Pkg01SourceText02.ForReady.trees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.ForReady.trees

/-- info: 'SvelteStatic.Pkg01SourceText02.ForReady.uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.ForReady.uncovered

/-- info: 'SvelteStatic.Pkg01SourceText02.forAwait_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.forAwait_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.asyncOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.asyncOn_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.reported_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.reported_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.withRef_mode_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.withRef_mode_runes

/-- info: 'SvelteStatic.Pkg01SourceText02.callDiags_watched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.callDiags_watched

/-- info: 'SvelteStatic.Pkg01SourceText02.runeWalk_watched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.runeWalk_watched

/-- info: 'SvelteStatic.Pkg01SourceText02.checkRunes_watched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.checkRunes_watched

/-- info: 'SvelteStatic.Pkg01SourceText02.binding_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.binding_none

/-- info: 'SvelteStatic.Pkg01SourceText02.refs_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.refs_free

/-- info: 'SvelteStatic.Pkg01SourceText02.classRefs_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.classRefs_free

/-- info: 'SvelteStatic.Pkg01SourceText02.checkMode_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.checkMode_props

/-- info: 'SvelteStatic.Pkg01SourceText02.role_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.role_declaration

/-- info: 'SvelteStatic.Pkg01SourceText02.checkMode_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.checkMode_legacy

/-- info: 'SvelteStatic.Pkg01SourceText02.checkAwait_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.checkAwait_codes

/-- info: 'SvelteStatic.Pkg01SourceText02.base_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.base_mode

/-- info: 'SvelteStatic.Pkg01SourceText02.name_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.name_reported

/-- info: 'SvelteStatic.Pkg01SourceText02.dollar_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.dollar_props

/-- info: 'SvelteStatic.Pkg01SourceText02.dollar_restProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.dollar_restProps

/-- info: 'SvelteStatic.Pkg01SourceText02.props_invalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.props_invalid_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.rest_props_invalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.rest_props_invalid_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.reactive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.reactive_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.reactive_tree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.reactive_tree_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.legacy_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.legacy_modes

/-- info: 'SvelteStatic.Pkg01SourceText02.runes_codes_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.runes_codes_legacy

/-- info: 'SvelteStatic.Pkg01SourceText02.form_let' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.form_let

/-- info: 'SvelteStatic.Pkg01SourceText02.marked_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.marked_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.attrFrags_role' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.attrFrags_role

/-- info: 'SvelteStatic.Pkg01SourceText02.declaration_frags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.declaration_frags

/-- info: 'SvelteStatic.Pkg01SourceText02.declaration_tag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.declaration_tag_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.declaration_tag_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.declaration_tag_runes

/-- info: 'SvelteStatic.Pkg01SourceText02.item_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.item_frag

/-- info: 'SvelteStatic.Pkg01SourceText02.topAwait_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.topAwait_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.checkAwait_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.checkAwait_off

/-- info: 'SvelteStatic.Pkg01SourceText02.checkAwait_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.checkAwait_legacy

/-- info: 'SvelteStatic.Pkg01SourceText02.awaitSpans_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.awaitSpans_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.base_legacyAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.base_legacyAwait

/-- info: 'SvelteStatic.Pkg01SourceText02.legacy_await_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.legacy_await_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.await_experimental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.await_experimental

/-- info: 'SvelteStatic.Pkg01SourceText02.instance_experimental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.instance_experimental

/-- info: 'SvelteStatic.Pkg01SourceText02.experimental_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.experimental_only

/-- info: 'SvelteStatic.Pkg01SourceText02.tla_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.tla_allowed

/-- info: 'SvelteStatic.Pkg01SourceText02.instance_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.instance_legacy

/-- info: 'SvelteStatic.Pkg01SourceText02.module_await_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.module_await_accepted

/-- info: 'SvelteStatic.Pkg01SourceText02.forAwaitIn_func' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.forAwaitIn_func

/-- info: 'SvelteStatic.Pkg01SourceText02.awaitIn_func' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.awaitIn_func

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_isModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_isModule

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_instance

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_module

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_items

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_bindings' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_bindings

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_flatMap

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_bind

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_filterMap

/-- info: 'SvelteStatic.Pkg01SourceText02.match_dollar' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.match_dollar

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_moduleFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_moduleFrame

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_declared

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_implicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_implicit

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_instanceFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_instanceFrame

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_effective

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_moduleEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_moduleEnv

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_topSnippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_topSnippet

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_scopeEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_scopeEnv

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_instanceEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_instanceEnv

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_rune

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_visits

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_code' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_code

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_frags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_frags

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_snippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_snippets

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_refs

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_classRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_classRefs

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_candidate

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_free

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_await

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_mode

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_storeSubscription' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_storeSubscription

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_storeSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_storeSub

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_isRune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_isRune

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_inst

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_mod

/-- info: 'SvelteStatic.Pkg01SourceText02.fragDecls_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.fragDecls_plain

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_scriptMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_scriptMap

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_scriptFlat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_scriptFlat

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_attrs

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_attrFlat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_attrFlat

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_storeDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_storeNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_storeNames

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_memberRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_memberRoot

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_bindTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_bindTarget

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_reassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_reassigned

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_assignCode

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_callDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_runeWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_runeWalk

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_runeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_runeDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.p1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p1

/-- info: 'SvelteStatic.Pkg01SourceText02.p2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p2

/-- info: 'SvelteStatic.Pkg01SourceText02.p3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p3

/-- info: 'SvelteStatic.Pkg01SourceText02.p4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p4

/-- info: 'SvelteStatic.Pkg01SourceText02.p5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p5

/-- info: 'SvelteStatic.Pkg01SourceText02.p6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p6

/-- info: 'SvelteStatic.Pkg01SourceText02.p7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p7

/-- info: 'SvelteStatic.Pkg01SourceText02.p8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p8

/-- info: 'SvelteStatic.Pkg01SourceText02.p9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p9

/-- info: 'SvelteStatic.Pkg01SourceText02.p10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p10

/-- info: 'SvelteStatic.Pkg01SourceText02.p11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p11

/-- info: 'SvelteStatic.Pkg01SourceText02.p12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p12

/-- info: 'SvelteStatic.Pkg01SourceText02.p13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p13

/-- info: 'SvelteStatic.Pkg01SourceText02.p14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p14

/-- info: 'SvelteStatic.Pkg01SourceText02.p15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p15

/-- info: 'SvelteStatic.Pkg01SourceText02.p16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p16

/-- info: 'SvelteStatic.Pkg01SourceText02.p17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p17

/-- info: 'SvelteStatic.Pkg01SourceText02.p18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p18

/-- info: 'SvelteStatic.Pkg01SourceText02.p19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.p19

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_base

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_ignores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_ignores

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_withRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_withRef

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_mkCtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_mkCtx

/-- info: 'SvelteStatic.Pkg01SourceText02.withRef_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.withRef_runes

/-- info: 'SvelteStatic.Pkg01SourceText02.check_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.check_plain

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkCompileOptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkCompileOptions

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkOptionsAttributes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkOptionsAttributes

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkCustomElementProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkCustomElementProps

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkStructure

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkPlacement

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkAutoClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkAutoClosed

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkElements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkElements

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkBindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkBindings

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_stripParens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_stripParens

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkTags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkTags

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkCustomRenderer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkCustomRenderer

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkRuneUsage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkRuneUsage

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkTypeScript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkTypeScript

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkBidi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkBidi

/-- info: 'SvelteStatic.Pkg01SourceText02.x_checkIgnoreWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.x_checkIgnoreWords

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_rules

/-- info: 'SvelteStatic.Pkg01SourceText02.checkAll_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.checkAll_plain

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_reassignedIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_reassignedIn

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_componentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_componentDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.any_map_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.any_map_plain

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_creation

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_tagInvalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.plain_tagInvalid

/-- info: 'SvelteStatic.Pkg01SourceText02.full_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.full_plain

/-- info: 'SvelteStatic.Pkg01SourceText02.core_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.core_append

/-- info: 'SvelteStatic.Pkg01SourceText02.core_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.core_nil

/-- info: 'SvelteStatic.Pkg01SourceText02.tracked_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.tracked_relabel

/-- info: 'SvelteStatic.Pkg01SourceText02.classExpr_relabel' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.classExpr_relabel

/-- info: 'SvelteStatic.Pkg01SourceText02.bindable_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.bindable_relabel

/-- info: 'SvelteStatic.Pkg01SourceText02.propsInit_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.propsInit_relabel

/-- info: 'SvelteStatic.Pkg01SourceText02.walk_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.walk_relabel

/-- info: 'SvelteStatic.Pkg01SourceText02.walkList_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.walkList_relabel

/-- info: 'SvelteStatic.Pkg01SourceText02.walkDecls_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.walkDecls_relabel

/-- info: 'SvelteStatic.Pkg01SourceText02.analyze_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.analyze_core

/-- info: 'SvelteStatic.Pkg01SourceText02.decls_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.decls_core

/-- info: 'SvelteStatic.Pkg01SourceText02.refs_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.refs_core

/-- info: 'SvelteStatic.Pkg01SourceText02.cls_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.cls_core

/-- info: 'SvelteStatic.Pkg01SourceText02.core_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.core_same

/-- info: 'SvelteStatic.Pkg01SourceText02.core_declMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.core_declMap

/-- info: 'SvelteStatic.Pkg01SourceText02.core_declarations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.core_declarations

/-- info: 'SvelteStatic.Pkg01SourceText02.core_await' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.core_await

/-- info: 'SvelteStatic.Pkg01SourceText02.core_arrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.core_arrow

/-- info: 'SvelteStatic.Pkg01SourceText02.core_targets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.core_targets

/-- info: 'SvelteStatic.Pkg01SourceText02.core_scopeList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.core_scopeList

/-- info: 'SvelteStatic.Pkg01SourceText02.core_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.core_entry

/-- info: 'SvelteStatic.Pkg01SourceText02.groupAt_relabel' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.groupAt_relabel

/-- info: 'SvelteStatic.Pkg01SourceText02.uSyn_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.uSyn_relabel

/-- info: 'SvelteStatic.Pkg01SourceText02.uSt_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.uSt_relabel

/-- info: 'SvelteStatic.Pkg01SourceText02.nested_label_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.nested_label_kept

/-- info: 'SvelteStatic.Pkg01SourceText02.erased_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.erased_append

/-- info: 'SvelteStatic.Pkg01SourceText02.erased_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.erased_nil

/-- info: 'SvelteStatic.Pkg01SourceText02.rest_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.rest_append

/-- info: 'SvelteStatic.Pkg01SourceText02.rest_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.rest_nil

/-- info: 'SvelteStatic.Pkg01SourceText02.Whole.enter' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.Whole.enter

/-- info: 'SvelteStatic.Pkg01SourceText02.tracked_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.tracked_strip

/-- info: 'SvelteStatic.Pkg01SourceText02.classExpr_strip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.classExpr_strip

/-- info: 'SvelteStatic.Pkg01SourceText02.awaitItems_rest' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.awaitItems_rest

/-- info: 'SvelteStatic.Pkg01SourceText02.walk_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.walk_kept

/-- info: 'SvelteStatic.Pkg01SourceText02.walkList_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.walkList_kept

/-- info: 'SvelteStatic.Pkg01SourceText02.walkDecls_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.walkDecls_kept

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_eraseTs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_eraseTs

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_rune

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_getRune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_getRune

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_visits

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_instanceFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_instanceFrame

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_scopeEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_scopeEnv

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_frags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_frags

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_snippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_snippets

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_refs

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_classRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_classRefs

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_candidate

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_free

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_storeSubscription' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_storeSubscription

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_storeSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_storeSub

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_isRune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_isRune

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_unmarked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_unmarked

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_storeDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_storeNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_storeNames

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_memberRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_memberRoot

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_bindTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_bindTarget

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_reassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_reassigned

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_assignCode

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_arrowOperand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_arrowOperand

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_placement

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_callDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_runeWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_runeWalk

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_runeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_runeDiags

/-- info: 'SvelteStatic.Pkg01SourceText02.q1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q1

/-- info: 'SvelteStatic.Pkg01SourceText02.q2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q2

/-- info: 'SvelteStatic.Pkg01SourceText02.q3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q3

/-- info: 'SvelteStatic.Pkg01SourceText02.q4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q4

/-- info: 'SvelteStatic.Pkg01SourceText02.q5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q5

/-- info: 'SvelteStatic.Pkg01SourceText02.q6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q6

/-- info: 'SvelteStatic.Pkg01SourceText02.q7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q7

/-- info: 'SvelteStatic.Pkg01SourceText02.q8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q8

/-- info: 'SvelteStatic.Pkg01SourceText02.q9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q9

/-- info: 'SvelteStatic.Pkg01SourceText02.q11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q11

/-- info: 'SvelteStatic.Pkg01SourceText02.q12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q12

/-- info: 'SvelteStatic.Pkg01SourceText02.q13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q13

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_referenceName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_referenceName

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_keyed

/-- info: 'SvelteStatic.Pkg01SourceText02.q14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q14

/-- info: 'SvelteStatic.Pkg01SourceText02.q15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q15

/-- info: 'SvelteStatic.Pkg01SourceText02.q16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q16

/-- info: 'SvelteStatic.Pkg01SourceText02.q17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q17

/-- info: 'SvelteStatic.Pkg01SourceText02.q18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q18

/-- info: 'SvelteStatic.Pkg01SourceText02.q19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.q19

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_ignores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_ignores

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_base

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_withRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_withRef

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_stripParens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_stripParens

/-- info: 'SvelteStatic.Pkg01SourceText02.r3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.r3

/-- info: 'SvelteStatic.Pkg01SourceText02.r8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.r8

/-- info: 'SvelteStatic.Pkg01SourceText02.r9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.r9

/-- info: 'SvelteStatic.Pkg01SourceText02.r11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.r11

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_rules

/-- info: 'SvelteStatic.Pkg01SourceText02.checkAll_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.checkAll_eq

/-- info: 'SvelteStatic.Pkg01SourceText02.rules_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.rules_kept

/-- info: 'SvelteStatic.Pkg01SourceText02.Whole.inv' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.Whole.inv

/-- info: 'SvelteStatic.Pkg01SourceText02.analyze_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.analyze_kept

/-- info: 'SvelteStatic.Pkg01SourceText02.filterMap_kept'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.filterMap_kept'

/-- info: 'SvelteStatic.Pkg01SourceText02.labels_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.labels_kept

/-- info: 'SvelteStatic.Pkg01SourceText02.arrows_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.arrows_kept

/-- info: 'SvelteStatic.Pkg01SourceText02.declMap_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.declMap_kept

/-- info: 'SvelteStatic.Pkg01SourceText02.declarations_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.declarations_kept

/-- info: 'SvelteStatic.Pkg01SourceText02.targets_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.targets_kept

/-- info: 'SvelteStatic.Pkg01SourceText02.scopes_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.scopes_kept

/-- info: 'SvelteStatic.Pkg01SourceText02.uSyn_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.uSyn_strip

/-- info: 'SvelteStatic.Pkg01SourceText02.uSt_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.uSt_strip

/-- info: 'SvelteStatic.Pkg01SourceText02.apart_at' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.apart_at

/-- info: 'SvelteStatic.Pkg01SourceText02.without_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.without_await

/-- info: 'SvelteStatic.Pkg01SourceText02.without_for' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.without_for

/-- info: 'SvelteStatic.Pkg01SourceText02.without_arrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.without_arrow

/-- info: 'SvelteStatic.Pkg01SourceText02.filterMap_ext'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.filterMap_ext'

/-- info: 'SvelteStatic.Pkg01SourceText02.checkAwait_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.checkAwait_eq

/-- info: 'SvelteStatic.Pkg01SourceText02.checkAwait_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.checkAwait_kept

/-- info: 'SvelteStatic.Pkg01SourceText02.checkAll_ctxIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.checkAll_ctxIn

/-- info: 'SvelteStatic.Pkg01SourceText02.ctxIn_without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.ctxIn_without

/-- info: 'SvelteStatic.Pkg01SourceText02.mode_without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.mode_without

/-- info: 'SvelteStatic.Pkg01SourceText02.module_script_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.module_script_accepted

/-- info: 'SvelteStatic.Pkg01SourceText02.instance_script_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.instance_script_accepted

/-- info: 'SvelteStatic.Pkg01SourceText02.labelsAgree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.labelsAgree_iff

/-- info: 'SvelteStatic.Pkg01SourceText02.trackedCtx_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText02.trackedCtx_strip

/-- info: 'SvelteStatic.Pkg01SourceText02.scoped_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText02.scoped_cons

/-- info: 'SvelteStatic.Pkg01SourceText02.scoped_push' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText02.scoped_push

/-- info: 'SvelteStatic.Pkg01SourceText02.scoped_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText02.scoped_label

/-- info: 'SvelteStatic.Pkg01SourceText02.trackedCtx_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText02.trackedCtx_relabel

/-- info: 'SvelteStatic.Pkg01SourceText02.fnParams_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText02.fnParams_scoped

/-- info: 'SvelteStatic.Pkg01SourceText02.sites_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText02.sites_same

/-- info: 'SvelteStatic.Pkg01SourceText02.core_classSites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText02.core_classSites

/-- info: 'SvelteStatic.Pkg01SourceText02.plain_reactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText02.plain_reactive

/-- info: 'SvelteStatic.Pkg01SourceText02.aw_bareExpr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText02.aw_bareExpr
