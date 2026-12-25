/-
  Annex D.7, work package 91-annex-b-legacy-02: the axioms that the theorems of the package depend
  on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteStatic.Pkg91AnnexBLegacy02Examples

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_cons
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_append
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_flatMap
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_map
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_filterMap
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_warn
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.cleanO_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.cleanO_none
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.cleanO_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.cleanO_some
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.cleanO_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.cleanO_map
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_toList_map
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.cleanC_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.cleanC_none
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.cleanC_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.cleanC_some
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.cleanO_bind
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkDuplicates
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.cleanC_checkDeclaredName
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkDollarNames
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkGlobalRefs
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkArguments
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_storeDiags
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkStores
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkDollarSnippets
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkImportsExports
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkMode
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.cleanC_assignCode
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkBinds
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkAwait
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.cleanC_placementCode
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_callDiags
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_walk
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkRunes
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkProps
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkAssignments
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkScriptWarnings
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkNonReactive
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkOptionsElement
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkAttributeDuplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkAttributeDuplicates
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.clean_checkComponentWide
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.FragIn.snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.FragIn.snoc
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.fragAt_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.fragAt_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.ignoreData_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.ignoreData_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.snoc_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.snoc_split
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.ignoreData_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.ignoreData_comment
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.ignoreData_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.ignoreData_text
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.ignoreData_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.ignoreData_other
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.own_ignores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.own_ignores
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.opened_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.opened_nodes
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.opened_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.opened_kind
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.visitBranches_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.visitBranches_eq
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.visitNode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.visitNode_eq
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.visitNodes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.visitNodes_spec
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.sub_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.sub_lt
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.knows_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.knows_step
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.visit_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.visit_place
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.place_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.place_visit
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.fragVisits_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.fragVisits_place
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.place_fragVisits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.place_fragVisits
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.attrValueOf_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.attrValueOf_eq_some
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.attrIs_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.attrIs_unique
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.hasAttr_iff_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.hasAttr_iff_exists
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.attrValueOf_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.attrValueOf_eq_none
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.attrNames_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.attrNames_contains
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.textChunks_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.textChunks_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.valueText_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.valueText_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.valueText_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.valueText_none
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.isText_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.isText_unique
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.oneExpression_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.oneExpression_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.oneExpression_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.oneExpression_none
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_ite_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_ite_nil
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.componentForm_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.componentForm_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.slotElement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.slotElement_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.kind_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.kind_snippet
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.parent_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.parent_form
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.parent_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.parent_component
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.parent_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.parent_snippet
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.ownerAnc_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.ownerAnc_element
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.ownerAnc_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.ownerAnc_node
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.owner_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.owner_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.owner_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.owner_unique
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.misplaced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.misplaced_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_dups
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.childSlotText_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.childSlotText_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.duplicate_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.takesSlot_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.takesSlot_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.kind_bne' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.kind_bne
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.badSlotItem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.badSlotItem_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.badFragmentItem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.badFragmentItem_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.selfOk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.selfOk_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_warn
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.fragment_not_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.fragment_not_slot
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_legacyElementDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_legacyElementDiags_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_elementDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_elementDiags_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.literal_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.literal_null
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.isCustomElement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.isCustomElement_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.nodeIgnores_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.nodeIgnores_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.Reported.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.Reported.congr
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.Reported.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.Reported.error
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_elements_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_elements_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_base_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_checkLegacy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_checkLegacy_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_renderSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_renderSpans
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.slotElements_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.slotElements_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_checkClassNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_checkClassNames
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_check_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_check_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_check_warning
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.slot_name_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.slot_name_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.slot_name_default_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.slot_name_default_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.slot_item_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.slot_item_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.badSlotItem_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.badSlotItem_cases
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.slot_deprecated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.slot_deprecated_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.slot_static_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.slot_static_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.check_placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.check_placement_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.not_misplaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.not_misplaced
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.slot_duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.slot_duplicate_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.fragment_placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.fragment_placement_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.fragment_item_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.fragment_item_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.badFragmentItem_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.badFragmentItem_cases
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.missing_this_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.missing_this_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.invalid_this_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.invalid_this_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.not_oneExpression_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.not_oneExpression_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.self_placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.self_placement_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.self_placement_other' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.self_placement_other
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.component_deprecated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.component_deprecated_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.self_deprecated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.self_deprecated_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.step_inTree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.step_inTree
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.ignored_cause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.ignored_cause
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.deprecated_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.deprecated_each
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.refersToSlots_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.refersToSlots_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.conflict_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.conflict_base
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.conflict_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.conflict_at_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.conflict_at_render
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.conflict_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.conflict_rejected
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.isDefaultContent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.isDefaultContent_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.split_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.split_erase
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_defaultDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_defaultDuplicates
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_placements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_placements
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.mem_checkSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.mem_checkSlots
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.checkSlots_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.checkSlots_other
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.slot_placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.slot_placement_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.slot_default_duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.slot_default_duplicate_iff
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.defaultContent_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.defaultContent_forms
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.Occurs.child' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.Occurs.child
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.slot_name_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.slot_name_valid
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.slot_element_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.slot_element_free
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.slot_attr_cause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.slot_attr_cause
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.Examples.places' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.Examples.places
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.Examples.elements' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.Examples.elements
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.Examples.distinct' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.Examples.distinct
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.Examples.occ_parent' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.Examples.occ_parent
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.Examples.occ_slot' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.Examples.occ_slot
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.Examples.occ_p' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.Examples.occ_p
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.Examples.no_shadow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.Examples.no_shadow
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.Examples.slot_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.Examples.slot_is
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.Examples.no_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.Examples.no_ref
/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.Examples.places_top' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.Examples.places_top

/-- info: 'SvelteStatic.Pkg91AnnexBLegacy02.inShadowRoot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg91AnnexBLegacy02.inShadowRoot_iff
