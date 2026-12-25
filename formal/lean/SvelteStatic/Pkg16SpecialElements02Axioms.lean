/-
  Annex D.3 (SvelteStatic): axiom audit of the package 16-special-elements-02, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules `Pkg16SpecialElements02*.lean` is listed here, in file order.
-/

import SvelteStatic.Pkg16SpecialElements02Examples

/-- info: 'SvelteStatic.Pkg16SpecialElements02.seen_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.seen_visit

/-- info: 'SvelteStatic.Pkg16SpecialElements02.seen_of_elemIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.seen_of_elemIn

/-- info: 'SvelteStatic.Pkg16SpecialElements02.within_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.within_mono

/-- info: 'SvelteStatic.Pkg16SpecialElements02.within_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.within_self

/-- info: 'SvelteStatic.Pkg16SpecialElements02.within_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.within_of_visit

/-- info: 'SvelteStatic.Pkg16SpecialElements02.mem_fragVisits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.mem_fragVisits_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_cons

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_append

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_flatMap

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_map

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_filterMap

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_warn

/-- info: 'SvelteStatic.Pkg16SpecialElements02.cleanO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.cleanO_none

/-- info: 'SvelteStatic.Pkg16SpecialElements02.cleanO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.cleanO_some

/-- info: 'SvelteStatic.Pkg16SpecialElements02.cleanO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.cleanO_map

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_toList_map

/-- info: 'SvelteStatic.Pkg16SpecialElements02.cleanC_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.cleanC_none

/-- info: 'SvelteStatic.Pkg16SpecialElements02.cleanC_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.cleanC_some

/-- info: 'SvelteStatic.Pkg16SpecialElements02.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.cleanO_bind

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg16SpecialElements02.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkArguments

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_storeDiags

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkStores

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkMode

/-- info: 'SvelteStatic.Pkg16SpecialElements02.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkBinds

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkAwait

/-- info: 'SvelteStatic.Pkg16SpecialElements02.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_callDiags

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_walk

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkRunes

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkProps

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkAttributeDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_dups

/-- info: 'SvelteStatic.Pkg16SpecialElements02.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg16SpecialElements02.isEventAttribute_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.isEventAttribute_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.singleExpression_forms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.singleExpression_forms

/-- info: 'SvelteStatic.Pkg16SpecialElements02.notSingle_forms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.notSingle_forms

/-- info: 'SvelteStatic.Pkg16SpecialElements02.not_titleNode_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.not_titleNode_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.illegalAttribute_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.illegalAttribute_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.passedThrough_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.passedThrough_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.passedThrough_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.passedThrough_cons

/-- info: 'SvelteStatic.Pkg16SpecialElements02.nearestHead_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.nearestHead_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.nearestHead_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.nearestHead_cons

/-- info: 'SvelteStatic.Pkg16SpecialElements02.inShadow_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.inShadow_cons

/-- info: 'SvelteStatic.Pkg16SpecialElements02.enclosing_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.enclosing_cons

/-- info: 'SvelteStatic.Pkg16SpecialElements02.decisive_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.decisive_congr

/-- info: 'SvelteStatic.Pkg16SpecialElements02.enclosing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.enclosing_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.regular_classifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.regular_classifies

/-- info: 'SvelteStatic.Pkg16SpecialElements02.regular_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.regular_unique

/-- info: 'SvelteStatic.Pkg16SpecialElements02.isTitleElement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.isTitleElement_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.titleContent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.titleContent_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.find_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.find_this

/-- info: 'SvelteStatic.Pkg16SpecialElements02.find_this_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.find_this_none

/-- info: 'SvelteStatic.Pkg16SpecialElements02.ThisAttribute.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.ThisAttribute.unique

/-- info: 'SvelteStatic.Pkg16SpecialElements02.thisAttribute_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.thisAttribute_exists

/-- info: 'SvelteStatic.Pkg16SpecialElements02.boundaryName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.boundaryName_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.foreign_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.foreign_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.badValue_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.badValue_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.mem_ite'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.mem_ite'

/-- info: 'SvelteStatic.Pkg16SpecialElements02.ite_eq_left'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.ite_eq_left'

/-- info: 'SvelteStatic.Pkg16SpecialElements02.mem_elementDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.mem_elementDiags_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.mem_base_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.severity_of_watched

/-- info: 'SvelteStatic.Pkg16SpecialElements02.suppressed_watched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.suppressed_watched

/-- info: 'SvelteStatic.Pkg16SpecialElements02.mem_checkClassNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.mem_checkClassNames

/-- info: 'SvelteStatic.Pkg16SpecialElements02.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.mem_check_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.code_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.code_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.code_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.code_at_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.reported_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.reported_window

/-- info: 'SvelteStatic.Pkg16SpecialElements02.reported_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.reported_body

/-- info: 'SvelteStatic.Pkg16SpecialElements02.reported_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.reported_head

/-- info: 'SvelteStatic.Pkg16SpecialElements02.reported_titleAttribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.reported_titleAttribute

/-- info: 'SvelteStatic.Pkg16SpecialElements02.reported_titleContent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.reported_titleContent

/-- info: 'SvelteStatic.Pkg16SpecialElements02.reported_missingThis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.reported_missingThis

/-- info: 'SvelteStatic.Pkg16SpecialElements02.reported_invalidThis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.reported_invalidThis

/-- info: 'SvelteStatic.Pkg16SpecialElements02.reported_boundaryAttribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.reported_boundaryAttribute

/-- info: 'SvelteStatic.Pkg16SpecialElements02.reported_boundaryValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.reported_boundaryValue

/-- info: 'SvelteStatic.Pkg16SpecialElements02.window_document_attributes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.window_document_attributes_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.window_document_attributes_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.window_document_attributes_at_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.body_attributes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.body_attributes_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.body_attributes_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.body_attributes_at_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.head_attributes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.head_attributes_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.head_attributes_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.head_attributes_at_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.title_attributes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.title_attributes_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.title_attributes_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.title_attributes_at_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.title_content_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.title_content_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.title_content_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.title_content_at_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.missing_this_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.missing_this_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.missing_this_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.missing_this_at_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.invalid_this_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.invalid_this_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.invalid_this_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.invalid_this_at_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.expression_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.expression_no_warning

/-- info: 'SvelteStatic.Pkg16SpecialElements02.invalid_this_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.invalid_this_forms

/-- info: 'SvelteStatic.Pkg16SpecialElements02.boundary_attribute_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.boundary_attribute_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.boundary_attribute_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.boundary_attribute_at_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.boundary_value_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.boundary_value_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.boundary_value_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.boundary_value_at_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.title_elsewhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.title_elsewhere

/-- info: 'SvelteStatic.Pkg16SpecialElements02.not_titleElement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.not_titleElement_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.title_elsewhere_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.title_elsewhere_regular

/-- info: 'SvelteStatic.Pkg16SpecialElements02.inst_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.inst_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.mod_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.mod_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.module_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.module_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.declared_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.declared_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.instance_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.instance_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.dollar_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.dollar_false

/-- info: 'SvelteStatic.Pkg16SpecialElements02.stores_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.stores_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.class_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.class_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.duplicates_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.duplicates_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.dollarNames_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.dollarNames_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.globals_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.globals_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.arguments_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.arguments_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.checkStores_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.checkStores_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.dollarSnippets_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.dollarSnippets_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.importsExports_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.importsExports_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.checkMode_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.checkMode_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.checkAwait_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.checkAwait_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.checkRunes_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.checkRunes_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.checkProps_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.checkProps_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.assignments_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.assignments_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.scriptWarnings_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.scriptWarnings_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.nonReactive_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.nonReactive_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.checkLegacy_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.checkLegacy_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.attributes_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.attributes_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.calm_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.calm_template

/-- info: 'SvelteStatic.Pkg16SpecialElements02.badDirectiveValue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.badDirectiveValue_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements02.not_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.not_warn

/-- info: 'SvelteStatic.Pkg16SpecialElements02.if_false_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.if_false_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.special_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.special_errors

/-- info: 'SvelteStatic.Pkg16SpecialElements02.event_attribute_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.event_attribute_accepted

/-- info: 'SvelteStatic.Pkg16SpecialElements02.hostItem_noError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.hostItem_noError

/-- info: 'SvelteStatic.Pkg16SpecialElements02.host_items_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.host_items_ok

/-- info: 'SvelteStatic.Pkg16SpecialElements02.boundaryItem_noError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.boundaryItem_noError

/-- info: 'SvelteStatic.Pkg16SpecialElements02.boundary_items_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.boundary_items_ok

/-- info: 'SvelteStatic.Pkg16SpecialElements02.bind_this_adds_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.bind_this_adds_nothing

/-- info: 'SvelteStatic.Pkg16SpecialElements02.bind_this_no_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.bind_this_no_duplicate

/-- info: 'SvelteStatic.Pkg16SpecialElements02.window_binding_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.window_binding_names

/-- info: 'SvelteStatic.Pkg16SpecialElements02.document_binding_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.document_binding_names

/-- info: 'SvelteStatic.Pkg16SpecialElements02.tag_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.tag_frag

/-- info: 'SvelteStatic.Pkg16SpecialElements02.tag_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.tag_ref

/-- info: 'SvelteStatic.Pkg16SpecialElements02.tag_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.tag_calm

/-- info: 'SvelteStatic.Pkg16SpecialElements02.tag_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.tag_wide

/-- info: 'SvelteStatic.Pkg16SpecialElements02.mem_fragmentDiags_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.mem_fragmentDiags_one

/-- info: 'SvelteStatic.Pkg16SpecialElements02.tag_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.tag_check

/-- info: 'SvelteStatic.Pkg16SpecialElements02.tag_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.tag_binds

/-- info: 'SvelteStatic.Pkg16SpecialElements02.tag_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.tag_checkBinds

/-- info: 'SvelteStatic.Pkg16SpecialElements02.errors_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.errors_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.host_notMixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.host_notMixed

/-- info: 'SvelteStatic.Pkg16SpecialElements02.host_notOptions' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.host_notOptions

/-- info: 'SvelteStatic.Pkg16SpecialElements02.host_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.host_check

/-- info: 'SvelteStatic.Pkg16SpecialElements02.host_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.host_accepted

/-- info: 'SvelteStatic.Pkg16SpecialElements02.boundary_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.boundary_plain

/-- info: 'SvelteStatic.Pkg16SpecialElements02.boundary_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.boundary_check

/-- info: 'SvelteStatic.Pkg16SpecialElements02.boundary_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.boundary_accepted

/-- info: 'SvelteStatic.Pkg16SpecialElements02.bind_this_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.bind_this_accepted

/-- info: 'SvelteStatic.Pkg16SpecialElements02.this_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.this_accepted

/-- info: 'SvelteStatic.Pkg16SpecialElements02.bind_this_next_to_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.bind_this_next_to_this

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.nil

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.cons

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.append

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.flatMap

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.map

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.filterMap

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.warn

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.noneO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.noneO

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.someO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.someO

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.noneC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.noneC

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.someC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.someC

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.mapO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.mapO

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.toListMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.toListMap

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.validateFlat_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.validateFlat_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkValue_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkValue_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.foldlM_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.foldlM_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.validate_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.validate_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkCompileOptions_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkCompileOptions_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.validateTagName_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.validateTagName_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.ite_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.ite_error

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.readCustomElement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.readCustomElement_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkOptionsAttributes_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkOptionsAttributes_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkCustomElementProps_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkCustomElementProps_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkStructure_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkStructure_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkPlacement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkPlacement_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkAutoClosed_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkAutoClosed_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkElements_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkElements_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkRuneUsage_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkRuneUsage_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkTags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkTags_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkCustomRenderer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkCustomRenderer_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkTypeScript_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkTypeScript_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkBidi_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkBidi_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.ignoreWordCode_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.ignoreWordCode_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.wordDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.wordDiags_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.checkIgnoreWords_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.checkIgnoreWords_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.complexDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.complexDiags_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.ruleDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.ruleDiags_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.nodesDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.nodesDiags_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Names.nodeDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Names.nodeDiags_clean

/-- info: 'SvelteStatic.Pkg16SpecialElements02.nameCode_not_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.nameCode_not_ok

/-- info: 'SvelteStatic.Pkg16SpecialElements02.mem_checkBindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.mem_checkBindings

/-- info: 'SvelteStatic.Pkg16SpecialElements02.bind_code_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.bind_code_source

/-- info: 'SvelteStatic.Pkg16SpecialElements02.hostBinding_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.hostBinding_valid

/-- info: 'SvelteStatic.Pkg16SpecialElements02.host_binding_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.host_binding_codes

/-- info: 'SvelteStatic.Pkg16SpecialElements02.host_bindings_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.host_bindings_accepted

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.places' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.places

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.distinct

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.not_single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.not_single

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.title1_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.title1_is

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.title2_is_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.title2_is_not

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.plain

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.single_h' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.single_h

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.no_text' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.no_text

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.erase

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.targetW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.targetW

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.targetThis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.targetThis

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.no_arrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.no_arrow

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.first_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.first_a

/-- info: 'SvelteStatic.Pkg16SpecialElements02.Examples.host_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements02.Examples.host_plain
