/-
  Annex D.7, work package 12-events-06: the axioms that the theorems of the package depend on. The
  build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteStatic.Pkg12Events06Examples

/-- info: 'SvelteStatic.Pkg12Events06.PlaceIn.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.PlaceIn.snoc
/-- info: 'SvelteStatic.Pkg12Events06.placeAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.placeAt_iff
/-- info: 'SvelteStatic.Pkg12Events06.PlaceAt.frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.PlaceAt.frag
/-- info: 'SvelteStatic.Pkg12Events06.place_of_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.place_of_frag
/-- info: 'SvelteStatic.Pkg12Events06.visit_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.visit_in
/-- info: 'SvelteStatic.Pkg12Events06.in_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.in_visit
/-- info: 'SvelteStatic.Pkg12Events06.visits_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.visits_place
/-- info: 'SvelteStatic.Pkg12Events06.place_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.place_visits
/-- info: 'SvelteStatic.Pkg12Events06.onName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.onName_iff
/-- info: 'SvelteStatic.Pkg12Events06.onName_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.onName_length
/-- info: 'SvelteStatic.Pkg12Events06.isEvent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.isEvent_iff
/-- info: 'SvelteStatic.Pkg12Events06.severalUnquoted_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.severalUnquoted_iff
/-- info: 'SvelteStatic.Pkg12Events06.handler_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.handler_iff
/-- info: 'SvelteStatic.Pkg12Events06.target_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.target_iff
/-- info: 'SvelteStatic.Pkg12Events06.isElement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.isElement_iff
/-- info: 'SvelteStatic.Pkg12Events06.mem_attrsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mem_attrsOf
/-- info: 'SvelteStatic.Pkg12Events06.mem_onSpans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mem_onSpans
/-- info: 'SvelteStatic.Pkg12Events06.mem_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mem_warn
/-- info: 'SvelteStatic.Pkg12Events06.mem_invalidHandler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mem_invalidHandler
/-- info: 'SvelteStatic.Pkg12Events06.mem_globalReference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mem_globalReference
/-- info: 'SvelteStatic.Pkg12Events06.mem_templateRules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mem_templateRules
/-- info: 'SvelteStatic.Pkg12Events06.mem_elementsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mem_elementsOf
/-- info: 'SvelteStatic.Pkg12Events06.mem_mixedRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mem_mixedRule
/-- info: 'SvelteStatic.Pkg12Events06.mem_onDirectives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mem_onDirectives
/-- info: 'SvelteStatic.Pkg12Events06.rule_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.rule_codes
/-- info: 'SvelteStatic.Pkg12Events06.checkEvents_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.checkEvents_other
/-- info: 'SvelteStatic.Pkg12Events06.mem_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mem_event
/-- info: 'SvelteStatic.Pkg12Events06.invalid_handler_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.invalid_handler_iff
/-- info: 'SvelteStatic.Pkg12Events06.no_expression_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.no_expression_iff
/-- info: 'SvelteStatic.Pkg12Events06.mixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mixed_iff
/-- info: 'SvelteStatic.Pkg12Events06.mixed_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mixed_at
/-- info: 'SvelteStatic.Pkg12Events06.plain_not_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.plain_not_other
/-- info: 'SvelteStatic.Pkg12Events06.global_reference_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.global_reference_iff
/-- info: 'SvelteStatic.Pkg12Events06.event_code_cause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.event_code_cause
/-- info: 'SvelteStatic.Pkg12Events06.other_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.other_case
/-- info: 'SvelteStatic.Pkg12Events06.other_case_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.other_case_rules
/-- info: 'SvelteStatic.Pkg12Events06.undeclared_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.undeclared_iff
/-- info: 'SvelteStatic.Pkg12Events06.mem_hideLets' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mem_hideLets
/-- info: 'SvelteStatic.Pkg12Events06.mem_slotEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mem_slotEnv
/-- info: 'SvelteStatic.Pkg12Events06.declared_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.declared_scope
/-- info: 'SvelteStatic.Pkg12Events06.place_scopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.place_scopes
/-- info: 'SvelteStatic.Pkg12Events06.declared_let' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.declared_let
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.on_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.on_ne
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.mapNodes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.mapNodes_eq
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.mapBranches_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.mapBranches_eq
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.mapOpt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.mapOpt_eq
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.filterMap_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.filterMap_inv
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.flatMap_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.flatMap_inv
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.any_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.any_inv
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.findSome_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.findSome_inv
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.item_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.item_inv
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.letBindings_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.letBindings_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.attrNames_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.attrNames_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.hasSlotAttr_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.hasSlotAttr_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.nodeDecls_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.nodeDecls_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.fragDecls_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.fragDecls_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.nodeSignificant_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.nodeSignificant_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.significant_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.significant_length
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.plainFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.plainFrame_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.contentFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.contentFrame_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.eachFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.eachFrame_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.snippetFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.snippetFrame_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.awaitFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.awaitFrame_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.visitNodes_cons_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.visitNodes_cons_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.visitNodes_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.visitNodes_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.visitNode_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.visitNode_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.visitBranches_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.visitBranches_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.visitElse_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.visitElse_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.visitPending_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.visitPending_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.visitEachElse_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.visitEachElse_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.visitClause_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.visitClause_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.topSnippetFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.topSnippetFrame_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.instanceFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.instanceFrame_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.rootEnv_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.rootEnv_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.fragVisits_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.fragVisits_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.flatMap_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.flatMap_visits
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.flatMap_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.flatMap_nodes
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.filterMap_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.filterMap_nodes
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.any_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.any_nodes
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.all_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.all_nodes
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isEmpty_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isEmpty_nodes
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.nodeFrags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.nodeFrags_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.fragOccs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.fragOccs_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.nameRefs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.nameRefs_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.rootSnippets_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.rootSnippets_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.mapSnippet_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.mapSnippet_name
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.mapSnippet_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.mapSnippet_span
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isExportableSnippet_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isExportableSnippet_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.templateRefOccs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.templateRefOccs_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.moduleSnippetFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.moduleSnippetFrame_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.refOccs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.refOccs_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.classRefOccs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.classRefOccs_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.effectiveRunes_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.effectiveRunes_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isStoreSubscription_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isStoreSubscription_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isStoreCandidate_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isStoreCandidate_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isFreeRune_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isFreeRune_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.determineMode_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.determineMode_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isUnmarked_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isUnmarked_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.mkCtx_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.mkCtx_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.storeDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.storeDiags_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.storeNames_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.storeNames_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkStores_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkStores_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkDuplicates_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkDuplicates_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkDollarSnippets_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkDollarSnippets_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.memberRoot_syn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.memberRoot_syn
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.memberRoot_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.memberRoot_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.beq_bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.beq_bind
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.bindingRune_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.bindingRune_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.bindTarget_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.bindTarget_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.binds_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.binds_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.flatMap_congr'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.flatMap_congr'
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.any_congr'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.any_congr'
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.filterMap_congr'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.filterMap_congr'
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.reassigned_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.reassigned_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.assignCode_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.assignCode_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkBinds_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkBinds_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkAwait_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkAwait_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.filterMap_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.filterMap_visits
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkImportsExports_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkImportsExports_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkMode_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkMode_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.runeRefs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.runeRefs_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.attributes_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.attributes_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.options_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.options_any
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.options_filterMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.options_filterMap
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.options_flatMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.options_flatMap
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.elements_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.elements_visits
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.runeDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.runeDiags_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkRunes_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkRunes_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkProps_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkProps_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkNonReactive_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkNonReactive_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkAttributeDuplicates_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkAttributeDuplicates_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkOptionsElement_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkOptionsElement_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkScriptWarnings_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkScriptWarnings_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.mapA_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.mapA_inv
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.mapA_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.mapA_name
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.attrs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.attrs_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.flatMap_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.flatMap_attrs
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.any_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.any_attrs
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.anyName_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.anyName_attrs
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isEvent_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isEvent_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.find_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.find_attrs
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isEmpty_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isEmpty_attrs
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.attrValueOf_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.attrValueOf_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.slotValue_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.slotValue_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.nameValue_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.nameValue_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.thisValue_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.thisValue_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isSlotElement_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isSlotElement_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.childSlotText_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.childSlotText_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.children_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.children_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.form_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.form_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.name_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.name_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.span_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.span_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.visitAncestors_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.visitAncestors_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.visitKind_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.visitKind_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isSlotElement_map'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isSlotElement_map'
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.any_nodes'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.any_nodes'
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.all_nodes'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.all_nodes'
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.snippets_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.snippets_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.filterMap_snippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.filterMap_snippets
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.any_snippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.any_snippets
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isTitleElement_map'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isTitleElement_map'
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isCustomElement_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isCustomElement_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.directiveDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.directiveDiags_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.legacyElementDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.legacyElementDiags_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isRegularLike_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isRegularLike_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.isComponentLike_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.isComponentLike_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.thisAttribute_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.thisAttribute_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.elementDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.elementDiags_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.nodeIgnores_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.nodeIgnores_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.fragmentDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.fragmentDiags_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkComponentWide_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkComponentWide_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkTemplate_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkTemplate_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkLegacy_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkLegacy_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.base_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.base_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.withRef_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.withRef_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.checkClassNames_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.checkClassNames_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.nodeSpan_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.nodeSpan_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.scriptIgnoreComment_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.scriptIgnoreComment_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.suppressed_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.suppressed_map
/-- info: 'SvelteStatic.Pkg12Events06.Quoted.check_mapOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Quoted.check_mapOn
/-- info: 'SvelteStatic.Pkg12Events06.unquote_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.unquote_keeps
/-- info: 'SvelteStatic.Pkg12Events06.isElement_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.isElement_map
/-- info: 'SvelteStatic.Pkg12Events06.attrsOf_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.attrsOf_map
/-- info: 'SvelteStatic.Pkg12Events06.onSpans_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.onSpans_map
/-- info: 'SvelteStatic.Pkg12Events06.nodeEnv_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.nodeEnv_map
/-- info: 'SvelteStatic.Pkg12Events06.attributeRules_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.attributeRules_map
/-- info: 'SvelteStatic.Pkg12Events06.elementsOf_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.elementsOf_map
/-- info: 'SvelteStatic.Pkg12Events06.templateRules_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.templateRules_map
/-- info: 'SvelteStatic.Pkg12Events06.mixedRule_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mixedRule_map
/-- info: 'SvelteStatic.Pkg12Events06.checkEvents_mapOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.checkEvents_mapOn
/-- info: 'SvelteStatic.Pkg12Events06.checkEvents_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.checkEvents_unquoted
/-- info: 'SvelteStatic.Pkg12Events06.check_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.check_unquoted
/-- info: 'SvelteStatic.Pkg12Events06.mode_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.mode_unquoted
/-- info: 'SvelteStatic.Pkg12Events06.quoted_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.quoted_event
/-- info: 'SvelteStatic.Pkg12Events06.start_char' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.start_char
/-- info: 'SvelteStatic.Pkg12Events06.part_char' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.part_char
/-- info: 'SvelteStatic.Pkg12Events06.ident_chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.ident_chars
/-- info: 'SvelteStatic.Pkg12Events06.ident_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.ident_text
/-- info: 'SvelteStatic.Pkg12Events06.shorthand_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.shorthand_name
/-- info: 'SvelteStatic.Pkg12Events06.shorthand_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.shorthand_event
/-- info: 'SvelteStatic.Pkg12Events06.shorthand_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.shorthand_accepted
/-- info: 'SvelteStatic.Pkg12Events06.longhand_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.longhand_keeps
/-- info: 'SvelteStatic.Pkg12Events06.checkEvents_longhand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.checkEvents_longhand
/-- info: 'SvelteStatic.Pkg12Events06.Examples.at1' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Examples.at1
/-- info: 'SvelteStatic.Pkg12Events06.Examples.at2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Examples.at2
/-- info: 'SvelteStatic.Pkg12Events06.Examples.at3' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Examples.at3
/-- info: 'SvelteStatic.Pkg12Events06.Examples.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Examples.plain
/-- info: 'SvelteStatic.Pkg12Events06.Examples.on_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Examples.on_name
/-- info: 'SvelteStatic.Pkg12Events06.Examples.is_identifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Examples.is_identifier
/-- info: 'SvelteStatic.Pkg12Events06.Examples.at4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Examples.at4
/-- info: 'SvelteStatic.Pkg12Events06.Examples.one_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Examples.one_tag
/-- info: 'SvelteStatic.Pkg12Events06.Examples.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg12Events06.Examples.accepted
