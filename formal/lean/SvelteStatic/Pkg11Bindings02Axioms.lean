/-
  Annex D.3 (SvelteStatic): axiom audit of the package 11-bindings-02, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg11Bindings02Clean.lean`, `Pkg11Bindings02.lean`, `Pkg11Bindings02Rules.lean`, `Pkg11Bindings02Lets.lean` and
  `Pkg11Bindings02Examples.lean` is listed here, in file order.
-/

import SvelteStatic.Pkg11Bindings02Examples

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_nil

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_cons

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_append

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_flatMap

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_map

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_filterMap

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_warn

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanO_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanO_none

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanO_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanO_some

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanO_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanO_map

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_toList_map

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanC_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanC_none

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanC_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanC_some

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanO_bind

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkArguments

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_storeDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkStores

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_callDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_walk

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkRunes

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkMode

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkAwait

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkProps

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkAttributeDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_dups

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_elementDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_fragmentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_fragmentDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.clean_checkTemplate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.clean_checkTemplate

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanX_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanX_nil

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanXO_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanXO_none

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanX_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanX_cons

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanXO_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanXO_some

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanX_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanX_append

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanX_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanX_flatMap

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanX_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanX_map

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanX_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanX_filterMap

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanX_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanX_warn

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanX_take' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanX_take

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanXO_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanXO_map

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanXO_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanXO_bind

/-- info: 'SvelteStatic.Pkg11Bindings02.cx1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx1

/-- info: 'SvelteStatic.Pkg11Bindings02.cx2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx2

/-- info: 'SvelteStatic.Pkg11Bindings02.cx3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx3

/-- info: 'SvelteStatic.Pkg11Bindings02.cx_placementDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx_placementDiag

/-- info: 'SvelteStatic.Pkg11Bindings02.cx_elementPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx_elementPlacement

/-- info: 'SvelteStatic.Pkg11Bindings02.cx_textPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx_textPlacement

/-- info: 'SvelteStatic.Pkg11Bindings02.cx_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx_elementDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.cx_renderDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx_renderDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.cx_debugDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx_debugDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.cx_wordDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx_wordDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.cx_htmlIgnoreDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx_htmlIgnoreDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.cx4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx4

/-- info: 'SvelteStatic.Pkg11Bindings02.cx5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx5

/-- info: 'SvelteStatic.Pkg11Bindings02.cx6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx6

/-- info: 'SvelteStatic.Pkg11Bindings02.cx7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx7

/-- info: 'SvelteStatic.Pkg11Bindings02.cx8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx8

/-- info: 'SvelteStatic.Pkg11Bindings02.cx9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx9

/-- info: 'SvelteStatic.Pkg11Bindings02.cx10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx10

/-- info: 'SvelteStatic.Pkg11Bindings02.cx11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx11

/-- info: 'SvelteStatic.Pkg11Bindings02.cx12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx12

/-- info: 'SvelteStatic.Pkg11Bindings02.cx13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx13

/-- info: 'SvelteStatic.Pkg11Bindings02.validateFlat_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.validateFlat_ok

/-- info: 'SvelteStatic.Pkg11Bindings02.checkValue_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.checkValue_ok

/-- info: 'SvelteStatic.Pkg11Bindings02.foldlM_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.foldlM_nil

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanA_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanA_validate

/-- info: 'SvelteStatic.Pkg11Bindings02.cx14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx14

/-- info: 'SvelteStatic.Pkg11Bindings02.cx_complexDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx_complexDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.cx_ruleDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx_ruleDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.cx_nodesDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx_nodesDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.cx_nodeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cx_nodeDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.cleanX_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.cleanX_rules

/-- info: 'SvelteStatic.Pkg11Bindings02.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.severity_of_watched

/-- info: 'SvelteStatic.Pkg11Bindings02.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.mem_base_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.mem_checkClassNames_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.mem_checkClassNames_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.mem_check_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.mem_unified_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.mem_unified_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.bare_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.bare_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.innermost_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.innermost_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.innermost_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.innermost_bare

/-- info: 'SvelteStatic.Pkg11Bindings02.inParens_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.inParens_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.bareExpr_eraseTs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.bareExpr_eraseTs

/-- info: 'SvelteStatic.Pkg11Bindings02.eraseTs_wrapper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.eraseTs_wrapper

/-- info: 'SvelteStatic.Pkg11Bindings02.bareExpr_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.bareExpr_self

/-- info: 'SvelteStatic.Pkg11Bindings02.valueExpression_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.valueExpression_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.valueExpression_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.valueExpression_unique

/-- info: 'SvelteStatic.Pkg11Bindings02.bindTarget_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.bindTarget_value

/-- info: 'SvelteStatic.Pkg11Bindings02.reference_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.reference_value

/-- info: 'SvelteStatic.Pkg11Bindings02.sequence_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.sequence_value

/-- info: 'SvelteStatic.Pkg11Bindings02.member_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.member_value

/-- info: 'SvelteStatic.Pkg11Bindings02.parenthesized_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.parenthesized_value

/-- info: 'SvelteStatic.Pkg11Bindings02.shorthand_none' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.shorthand_none

/-- info: 'SvelteStatic.Pkg11Bindings02.optRune_beq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.optRune_beq

/-- info: 'SvelteStatic.Pkg11Bindings02.assignCode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.assignCode_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.mem_checkBinds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.mem_checkBinds_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.watched_of_onlyBinds' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.watched_of_onlyBinds

/-- info: 'SvelteStatic.Pkg11Bindings02.reported_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.reported_mode

/-- info: 'SvelteStatic.Pkg11Bindings02.mem_binds_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.mem_binds_scope

/-- info: 'SvelteStatic.Pkg11Bindings02.check_iff_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.check_iff_base

/-- info: 'SvelteStatic.Pkg11Bindings02.assignments_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.assignments_code

/-- info: 'SvelteStatic.Pkg11Bindings02.only_binds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.only_binds_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.reported_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.reported_mem

/-- info: 'SvelteStatic.Pkg11Bindings02.elementScope_inTemplate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.elementScope_inTemplate

/-- info: 'SvelteStatic.Pkg11Bindings02.elementScope_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.elementScope_exists

/-- info: 'SvelteStatic.Pkg11Bindings02.at_directive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.at_directive_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.missing_name_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.missing_name_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.text_value_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.text_value_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.plain_named' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.plain_named

/-- info: 'SvelteStatic.Pkg11Bindings02.sameKey_named' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.sameKey_named

/-- info: 'SvelteStatic.Pkg11Bindings02.duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.duplicate_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.duplicate_attribute_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.duplicate_attribute_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.duplicate_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.duplicate_pair

/-- info: 'SvelteStatic.Pkg11Bindings02.this_repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.this_repeated

/-- info: 'SvelteStatic.Pkg11Bindings02.class_style_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.class_style_never

/-- info: 'SvelteStatic.Pkg11Bindings02.class_style_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.class_style_after

/-- info: 'SvelteStatic.Pkg11Bindings02.invalid_expression_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.invalid_expression_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.expression_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.expression_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.this_shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.this_shorthand

/-- info: 'SvelteStatic.Pkg11Bindings02.invalid_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.invalid_other

/-- info: 'SvelteStatic.Pkg11Bindings02.invalid_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.invalid_member

/-- info: 'SvelteStatic.Pkg11Bindings02.arity_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.arity_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.parens_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.parens_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.group_function_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.group_function_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.group_snippet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.group_snippet_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.unresolved_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.unresolved_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.member_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.member_accepted

/-- info: 'SvelteStatic.Pkg11Bindings02.this_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.this_unresolved

/-- info: 'SvelteStatic.Pkg11Bindings02.watched_of_assignError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.watched_of_assignError

/-- info: 'SvelteStatic.Pkg11Bindings02.assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.assignment

/-- info: 'SvelteStatic.Pkg11Bindings02.assignment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.assignment_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.constant_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.constant_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.member_no_assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.member_no_assignment

/-- info: 'SvelteStatic.Pkg11Bindings02.binding_position' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.binding_position

/-- info: 'SvelteStatic.Pkg11Bindings02.await_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.await_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.await_accessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.await_accessor

/-- info: 'SvelteStatic.Pkg11Bindings02.await_in_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.await_in_function

/-- info: 'SvelteStatic.Pkg11Bindings02.await_without_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.await_without_option

/-- info: 'SvelteStatic.Pkg11Bindings02.checked_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.checked_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.package_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.package_codes

/-- info: 'SvelteStatic.Pkg11Bindings02.lookup_hide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.lookup_hide

/-- info: 'SvelteStatic.Pkg11Bindings02.resolve_hide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.resolve_hide

/-- info: 'SvelteStatic.Pkg11Bindings02.resolve_slotEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.resolve_slotEnv

/-- info: 'SvelteStatic.Pkg11Bindings02.tagScope_let' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.tagScope_let

/-- info: 'SvelteStatic.Pkg11Bindings02.tagScope_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.tagScope_plain

/-- info: 'SvelteStatic.Pkg11Bindings02.tagScope_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.tagScope_exists

/-- info: 'SvelteStatic.Pkg11Bindings02.tagScope_inTemplate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.tagScope_inTemplate

/-- info: 'SvelteStatic.Pkg11Bindings02.mem_bindDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.mem_bindDiags

/-- info: 'SvelteStatic.Pkg11Bindings02.reported_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.reported_env

/-- info: 'SvelteStatic.Pkg11Bindings02.assignDiags_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.assignDiags_code

/-- info: 'SvelteStatic.Pkg11Bindings02.lets_binds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.lets_binds_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.lets_same_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.lets_same_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.lets_directive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.lets_directive_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.lets_unresolved_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.lets_unresolved_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.lets_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.lets_accepted

/-- info: 'SvelteStatic.Pkg11Bindings02.lets_group_snippet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.lets_group_snippet_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.lets_assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.lets_assignment

/-- info: 'SvelteStatic.Pkg11Bindings02.lets_assignment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.lets_assignment_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.lets_constant_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.lets_constant_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.reference_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.reference_unique

/-- info: 'SvelteStatic.Pkg11Bindings02.own_let' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.own_let

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.inTemplate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.inTemplate_iff

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.inT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.inT

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.distinct

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.notTop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.notTop

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.value_dir' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.value_dir

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.bare_u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.bare_u

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.bare_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.bare_seq

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.bare_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.bare_mem

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.group1_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.group1_seq

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.group2_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.group2_member

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.this2_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.this2_reference

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.value_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.value_reference

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.bindX_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.bindX_reference

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.scope

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.inTemplateL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.inTemplateL

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.distinctL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.distinctL

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.inT3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.inT3

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.soleAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.soleAt

/-- info: 'SvelteStatic.Pkg11Bindings02.Examples.counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings02.Examples.counts
