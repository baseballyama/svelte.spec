/-
  Annex D.3 (SvelteStatic), work package 13-transitions-02: axiom audit of the acceptance of transition and animate directives,
  in the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends
  on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the modules is listed, in file order.
-/
import SvelteStatic.Pkg13Transitions02Map
import SvelteStatic.Pkg13Transitions02Ctx
import SvelteStatic.Pkg13Transitions02Check
import SvelteStatic.Pkg13Transitions02Role
import SvelteStatic.Pkg13Transitions02Element
import SvelteStatic.Pkg13Transitions02Strip
import SvelteStatic.Pkg13Transitions02Quiet
import SvelteStatic.Pkg13Transitions02Accept
import SvelteStatic.Pkg13Transitions02Source
import SvelteStatic.Pkg13Transitions02Use
import SvelteStatic.Pkg13Transitions02Examples

/-- info: 'SvelteStatic.Pkg13Transitions02.motion_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.motion_ne

/-- info: 'SvelteStatic.Pkg13Transitions02.motionOrUse_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.motionOrUse_ne

/-- info: 'SvelteStatic.Pkg13Transitions02.KeepsName.motionOrUse' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.KeepsName.motionOrUse

/-- info: 'SvelteStatic.Pkg13Transitions02.KeepsName.ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.KeepsName.ne

/-- info: 'SvelteStatic.Pkg13Transitions02.mapNodes_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.mapNodes_eq

/-- info: 'SvelteStatic.Pkg13Transitions02.mapBranches_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.mapBranches_eq

/-- info: 'SvelteStatic.Pkg13Transitions02.mapOpt_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.mapOpt_eq

/-- info: 'SvelteStatic.Pkg13Transitions02.filterMap_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.filterMap_inv

/-- info: 'SvelteStatic.Pkg13Transitions02.flatMap_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.flatMap_inv

/-- info: 'SvelteStatic.Pkg13Transitions02.any_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.any_inv

/-- info: 'SvelteStatic.Pkg13Transitions02.findSome_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.findSome_inv

/-- info: 'SvelteStatic.Pkg13Transitions02.item_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.item_inv

/-- info: 'SvelteStatic.Pkg13Transitions02.inv_of_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.inv_of_other

/-- info: 'SvelteStatic.Pkg13Transitions02.letBindings_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.letBindings_map

/-- info: 'SvelteStatic.Pkg13Transitions02.attrNames_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.attrNames_map

/-- info: 'SvelteStatic.Pkg13Transitions02.hasSlotAttr_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.hasSlotAttr_map

/-- info: 'SvelteStatic.Pkg13Transitions02.nodeDecls_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.nodeDecls_map

/-- info: 'SvelteStatic.Pkg13Transitions02.fragDecls_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.fragDecls_map

/-- info: 'SvelteStatic.Pkg13Transitions02.nodeSignificant_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.nodeSignificant_map

/-- info: 'SvelteStatic.Pkg13Transitions02.significant_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.significant_length

/-- info: 'SvelteStatic.Pkg13Transitions02.plainFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.plainFrame_map

/-- info: 'SvelteStatic.Pkg13Transitions02.contentFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.contentFrame_map

/-- info: 'SvelteStatic.Pkg13Transitions02.eachFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.eachFrame_map

/-- info: 'SvelteStatic.Pkg13Transitions02.snippetFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.snippetFrame_map

/-- info: 'SvelteStatic.Pkg13Transitions02.awaitFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.awaitFrame_map

/-- info: 'SvelteStatic.Pkg13Transitions02.visitNodes_cons_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.visitNodes_cons_map

/-- info: 'SvelteStatic.Pkg13Transitions02.visitNodes_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.visitNodes_map

/-- info: 'SvelteStatic.Pkg13Transitions02.visitNode_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.visitNode_map

/-- info: 'SvelteStatic.Pkg13Transitions02.visitBranches_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.visitBranches_map

/-- info: 'SvelteStatic.Pkg13Transitions02.visitElse_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.visitElse_map

/-- info: 'SvelteStatic.Pkg13Transitions02.visitPending_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.visitPending_map

/-- info: 'SvelteStatic.Pkg13Transitions02.visitEachElse_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.visitEachElse_map

/-- info: 'SvelteStatic.Pkg13Transitions02.visitClause_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.visitClause_map

/-- info: 'SvelteStatic.Pkg13Transitions02.topSnippetFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.topSnippetFrame_map

/-- info: 'SvelteStatic.Pkg13Transitions02.instanceFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.instanceFrame_map

/-- info: 'SvelteStatic.Pkg13Transitions02.rootEnv_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.rootEnv_map

/-- info: 'SvelteStatic.Pkg13Transitions02.fragVisits_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.fragVisits_map

/-- info: 'SvelteStatic.Pkg13Transitions02.flatMap_visits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.flatMap_visits

/-- info: 'SvelteStatic.Pkg13Transitions02.flatMap_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.flatMap_nodes

/-- info: 'SvelteStatic.Pkg13Transitions02.filterMap_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.filterMap_nodes

/-- info: 'SvelteStatic.Pkg13Transitions02.any_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.any_nodes

/-- info: 'SvelteStatic.Pkg13Transitions02.all_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.all_nodes

/-- info: 'SvelteStatic.Pkg13Transitions02.isEmpty_nodes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isEmpty_nodes

/-- info: 'SvelteStatic.Pkg13Transitions02.nodeFrags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.nodeFrags_map

/-- info: 'SvelteStatic.Pkg13Transitions02.fragOccs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.fragOccs_map

/-- info: 'SvelteStatic.Pkg13Transitions02.nameRefs_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.nameRefs_role

/-- info: 'SvelteStatic.Pkg13Transitions02.nameRefs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.nameRefs_map

/-- info: 'SvelteStatic.Pkg13Transitions02.rootSnippets_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.rootSnippets_map

/-- info: 'SvelteStatic.Pkg13Transitions02.mapSnippet_name' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.mapSnippet_name

/-- info: 'SvelteStatic.Pkg13Transitions02.mapSnippet_span' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.mapSnippet_span

/-- info: 'SvelteStatic.Pkg13Transitions02.isExportableSnippet_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isExportableSnippet_map

/-- info: 'SvelteStatic.Pkg13Transitions02.templateRefOccs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.templateRefOccs_map

/-- info: 'SvelteStatic.Pkg13Transitions02.moduleSnippetFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.moduleSnippetFrame_map

/-- info: 'SvelteStatic.Pkg13Transitions02.place_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.place_map

/-- info: 'SvelteStatic.Pkg13Transitions02.refOccs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.refOccs_map

/-- info: 'SvelteStatic.Pkg13Transitions02.classRefOccs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.classRefOccs_map

/-- info: 'SvelteStatic.Pkg13Transitions02.effectiveRunes_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.effectiveRunes_map

/-- info: 'SvelteStatic.Pkg13Transitions02.isStoreSubscription_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isStoreSubscription_map

/-- info: 'SvelteStatic.Pkg13Transitions02.isStoreCandidate_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isStoreCandidate_map

/-- info: 'SvelteStatic.Pkg13Transitions02.isFreeRune_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isFreeRune_map

/-- info: 'SvelteStatic.Pkg13Transitions02.determineMode_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.determineMode_map

/-- info: 'SvelteStatic.Pkg13Transitions02.isUnmarked_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isUnmarked_map

/-- info: 'SvelteStatic.Pkg13Transitions02.mkCtx_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.mkCtx_map

/-- info: 'SvelteStatic.Pkg13Transitions02.storeDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.storeDiags_map

/-- info: 'SvelteStatic.Pkg13Transitions02.storeNames_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.storeNames_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkStores_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkStores_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkDuplicates_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkDuplicates_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkDollarSnippets_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkDollarSnippets_map

/-- info: 'SvelteStatic.Pkg13Transitions02.memberRoot_syn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.memberRoot_syn

/-- info: 'SvelteStatic.Pkg13Transitions02.memberRoot_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.memberRoot_map

/-- info: 'SvelteStatic.Pkg13Transitions02.beq_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.beq_bind

/-- info: 'SvelteStatic.Pkg13Transitions02.bindingRune_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.bindingRune_map

/-- info: 'SvelteStatic.Pkg13Transitions02.bindTarget_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.bindTarget_map

/-- info: 'SvelteStatic.Pkg13Transitions02.not_motion_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.not_motion_bind

/-- info: 'SvelteStatic.Pkg13Transitions02.binds_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.binds_map

/-- info: 'SvelteStatic.Pkg13Transitions02.flatMap_congr'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.flatMap_congr'

/-- info: 'SvelteStatic.Pkg13Transitions02.any_congr'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.any_congr'

/-- info: 'SvelteStatic.Pkg13Transitions02.filterMap_congr'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.filterMap_congr'

/-- info: 'SvelteStatic.Pkg13Transitions02.reassigned_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.reassigned_map

/-- info: 'SvelteStatic.Pkg13Transitions02.assignCode_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.assignCode_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkBinds_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkBinds_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkAwait_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkAwait_map

/-- info: 'SvelteStatic.Pkg13Transitions02.filterMap_visits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.filterMap_visits

/-- info: 'SvelteStatic.Pkg13Transitions02.checkImportsExports_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkImportsExports_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkMode_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkMode_map

/-- info: 'SvelteStatic.Pkg13Transitions02.runeRefs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.runeRefs_map

/-- info: 'SvelteStatic.Pkg13Transitions02.attributes_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.attributes_map

/-- info: 'SvelteStatic.Pkg13Transitions02.options_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.options_any

/-- info: 'SvelteStatic.Pkg13Transitions02.options_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.options_filterMap

/-- info: 'SvelteStatic.Pkg13Transitions02.options_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.options_flatMap

/-- info: 'SvelteStatic.Pkg13Transitions02.elements_visits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.elements_visits

/-- info: 'SvelteStatic.Pkg13Transitions02.runeDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.runeDiags_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkRunes_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkRunes_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkProps_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkProps_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkNonReactive_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkNonReactive_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkAttributeDuplicates_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkAttributeDuplicates_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkOptionsElement_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkOptionsElement_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkScriptWarnings_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkScriptWarnings_map

/-- info: 'SvelteStatic.Pkg13Transitions02.KeepsName.kindMap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.KeepsName.kindMap

/-- info: 'SvelteStatic.Pkg13Transitions02.role_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.role_ne

/-- info: 'SvelteStatic.Pkg13Transitions02.frag_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.frag_pattern

/-- info: 'SvelteStatic.Pkg13Transitions02.checkDuplicates_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkDuplicates_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkDollarNames_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkDollarNames_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkGlobalRefs_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkGlobalRefs_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkArguments_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkArguments_role

/-- info: 'SvelteStatic.Pkg13Transitions02.filter_role' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.filter_role

/-- info: 'SvelteStatic.Pkg13Transitions02.filterMap_role' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.filterMap_role

/-- info: 'SvelteStatic.Pkg13Transitions02.storeDiags_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.storeDiags_role

/-- info: 'SvelteStatic.Pkg13Transitions02.storeNames_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.storeNames_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkStores_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkStores_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkDollarSnippets_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkDollarSnippets_role

/-- info: 'SvelteStatic.Pkg13Transitions02.reassigned_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.reassigned_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkImportsExports_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkImportsExports_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkMode_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkMode_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkBinds_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkBinds_role

/-- info: 'SvelteStatic.Pkg13Transitions02.awaitRole_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.awaitRole_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkAwait_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkAwait_role

/-- info: 'SvelteStatic.Pkg13Transitions02.runeDiags_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.runeDiags_role

/-- info: 'SvelteStatic.Pkg13Transitions02.runeRefs_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.runeRefs_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkRunes_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkRunes_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkProps_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkProps_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkAssignments_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkAssignments_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkNonReactive_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkNonReactive_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkLegacy_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkLegacy_role

/-- info: 'SvelteStatic.Pkg13Transitions02.base_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.base_role

/-- info: 'SvelteStatic.Pkg13Transitions02.checkClassNames_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkClassNames_role

/-- info: 'SvelteStatic.Pkg13Transitions02.mapD_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.mapD_ne

/-- info: 'SvelteStatic.Pkg13Transitions02.mapD_name' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.mapD_name

/-- info: 'SvelteStatic.Pkg13Transitions02.mapD_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.mapD_inv

/-- info: 'SvelteStatic.Pkg13Transitions02.dirs_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.dirs_map

/-- info: 'SvelteStatic.Pkg13Transitions02.filterMap_dirs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.filterMap_dirs

/-- info: 'SvelteStatic.Pkg13Transitions02.flatMap_dirs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.flatMap_dirs

/-- info: 'SvelteStatic.Pkg13Transitions02.bindNamed_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.bindNamed_dirs

/-- info: 'SvelteStatic.Pkg13Transitions02.isEmpty_attrs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isEmpty_attrs

/-- info: 'SvelteStatic.Pkg13Transitions02.attrValueOf_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.attrValueOf_map

/-- info: 'SvelteStatic.Pkg13Transitions02.isSlotElement_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isSlotElement_map

/-- info: 'SvelteStatic.Pkg13Transitions02.childSlotText_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.childSlotText_map

/-- info: 'SvelteStatic.Pkg13Transitions02.children_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.children_map

/-- info: 'SvelteStatic.Pkg13Transitions02.form_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.form_map

/-- info: 'SvelteStatic.Pkg13Transitions02.name_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.name_map

/-- info: 'SvelteStatic.Pkg13Transitions02.span_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.span_map

/-- info: 'SvelteStatic.Pkg13Transitions02.visitAncestors_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.visitAncestors_map

/-- info: 'SvelteStatic.Pkg13Transitions02.visitKind_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.visitKind_map

/-- info: 'SvelteStatic.Pkg13Transitions02.isSlotElement_map'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isSlotElement_map'

/-- info: 'SvelteStatic.Pkg13Transitions02.any_nodes'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.any_nodes'

/-- info: 'SvelteStatic.Pkg13Transitions02.all_nodes'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.all_nodes'

/-- info: 'SvelteStatic.Pkg13Transitions02.snippets_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.snippets_map

/-- info: 'SvelteStatic.Pkg13Transitions02.filterMap_snippets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.filterMap_snippets

/-- info: 'SvelteStatic.Pkg13Transitions02.any_snippets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.any_snippets

/-- info: 'SvelteStatic.Pkg13Transitions02.isTitleElement_map'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isTitleElement_map'

/-- info: 'SvelteStatic.Pkg13Transitions02.isCustomElement_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isCustomElement_map

/-- info: 'SvelteStatic.Pkg13Transitions02.directiveDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.directiveDiags_map

/-- info: 'SvelteStatic.Pkg13Transitions02.legacyElementDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.legacyElementDiags_map

/-- info: 'SvelteStatic.Pkg13Transitions02.isRegularLike_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isRegularLike_map

/-- info: 'SvelteStatic.Pkg13Transitions02.isComponentLike_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isComponentLike_map

/-- info: 'SvelteStatic.Pkg13Transitions02.thisAttribute_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.thisAttribute_map

/-- info: 'SvelteStatic.Pkg13Transitions02.sameMotion_of_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.sameMotion_of_kind

/-- info: 'SvelteStatic.Pkg13Transitions02.elementDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.elementDiags_map

/-- info: 'SvelteStatic.Pkg13Transitions02.nodeIgnores_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.nodeIgnores_map

/-- info: 'SvelteStatic.Pkg13Transitions02.fragmentDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.fragmentDiags_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkComponentWide_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkComponentWide_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkTemplate_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkTemplate_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkLegacy_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkLegacy_map

/-- info: 'SvelteStatic.Pkg13Transitions02.base_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.base_map

/-- info: 'SvelteStatic.Pkg13Transitions02.withRef_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.withRef_map

/-- info: 'SvelteStatic.Pkg13Transitions02.checkClassNames_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkClassNames_map

/-- info: 'SvelteStatic.Pkg13Transitions02.nodeSpan_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.nodeSpan_map

/-- info: 'SvelteStatic.Pkg13Transitions02.scriptIgnoreComment_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.scriptIgnoreComment_map

/-- info: 'SvelteStatic.Pkg13Transitions02.suppressed_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.suppressed_role

/-- info: 'SvelteStatic.Pkg13Transitions02.suppressed_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.suppressed_map

/-- info: 'SvelteStatic.Pkg13Transitions02.check_mapMotion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.check_mapMotion

/-- info: 'SvelteStatic.Pkg13Transitions02.keeps_modifiers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.keeps_modifiers

/-- info: 'SvelteStatic.Pkg13Transitions02.check_modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.check_modifiers

/-- info: 'SvelteStatic.Pkg13Transitions02.isMotion_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.isMotion_iff

/-- info: 'SvelteStatic.Pkg13Transitions02.strip_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.strip_filterMap

/-- info: 'SvelteStatic.Pkg13Transitions02.strip_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.strip_any

/-- info: 'SvelteStatic.Pkg13Transitions02.strip_findSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.strip_findSome

/-- info: 'SvelteStatic.Pkg13Transitions02.strip_dirs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.strip_dirs

/-- info: 'SvelteStatic.Pkg13Transitions02.rest_filterMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.rest_filterMap

/-- info: 'SvelteStatic.Pkg13Transitions02.rest_flatMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.rest_flatMap

/-- info: 'SvelteStatic.Pkg13Transitions02.strip_attrValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.strip_attrValue

/-- info: 'SvelteStatic.Pkg13Transitions02.strip_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.strip_names

/-- info: 'SvelteStatic.Pkg13Transitions02.mem_strip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.mem_strip

/-- info: 'SvelteStatic.Pkg13Transitions02.reported_strip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.reported_strip

/-- info: 'SvelteStatic.Pkg13Transitions02.legacy_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.legacy_strip

/-- info: 'SvelteStatic.Pkg13Transitions02.directives_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.directives_strip

/-- info: 'SvelteStatic.Pkg13Transitions02.all_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.all_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.all_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.all_one

/-- info: 'SvelteStatic.Pkg13Transitions02.all_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.all_append

/-- info: 'SvelteStatic.Pkg13Transitions02.motion_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.motion_strip

/-- info: 'SvelteStatic.Pkg13Transitions02.motion_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.motion_accepted

/-- info: 'SvelteStatic.Pkg13Transitions02.inst_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.inst_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.mod_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.mod_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.module_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.module_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.declared_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.declared_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.instance_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.instance_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.binds_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.binds_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.dollar_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.dollar_false

/-- info: 'SvelteStatic.Pkg13Transitions02.stores_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.stores_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.class_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.class_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.duplicates_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.duplicates_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.dollarNames_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.dollarNames_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.globals_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.globals_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.arguments_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.arguments_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.checkStores_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkStores_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.dollarSnippets_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.dollarSnippets_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.importsExports_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.importsExports_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.checkMode_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkMode_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.checkBinds_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkBinds_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.checkAwait_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkAwait_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.checkRunes_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkRunes_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.checkProps_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkProps_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.assignments_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.assignments_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.scriptWarnings_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.scriptWarnings_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.nonReactive_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.nonReactive_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.checkLegacy_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.checkLegacy_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.attributes_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.attributes_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.quiet_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.quiet_template

/-- info: 'SvelteStatic.Pkg13Transitions02.dup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.dup_eq

/-- info: 'SvelteStatic.Pkg13Transitions02.site_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.site_visit

/-- info: 'SvelteStatic.Pkg13Transitions02.site_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.site_frag

/-- info: 'SvelteStatic.Pkg13Transitions02.site_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.site_ref

/-- info: 'SvelteStatic.Pkg13Transitions02.content_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.content_nil

/-- info: 'SvelteStatic.Pkg13Transitions02.site_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.site_quiet

/-- info: 'SvelteStatic.Pkg13Transitions02.site_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.site_wide

/-- info: 'SvelteStatic.Pkg13Transitions02.fragment_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.fragment_one

/-- info: 'SvelteStatic.Pkg13Transitions02.site_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.site_diag

/-- info: 'SvelteStatic.Pkg13Transitions02.visit_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.visit_exists

/-- info: 'SvelteStatic.Pkg13Transitions02.site_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.site_error

/-- info: 'SvelteStatic.Pkg13Transitions02.title_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.title_site

/-- info: 'SvelteStatic.Pkg13Transitions02.reported_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.reported_error

/-- info: 'SvelteStatic.Pkg13Transitions02.motion_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.motion_check

/-- info: 'SvelteStatic.Pkg13Transitions02.motion_accepted_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.motion_accepted_check

/-- info: 'SvelteStatic.Pkg13Transitions02.bare_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.bare_accepted

/-- info: 'SvelteStatic.Pkg13Transitions02.motion_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.motion_listed

/-- info: 'SvelteStatic.Pkg13Transitions02.dir_motion' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.dir_motion

/-- info: 'SvelteStatic.Pkg13Transitions02.one_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.one_twice

/-- info: 'SvelteStatic.Pkg13Transitions02.one_has' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.one_has

/-- info: 'SvelteStatic.Pkg13Transitions02.motion_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.motion_source

/-- info: 'SvelteStatic.Pkg13Transitions02.keeps_asUse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.keeps_asUse

/-- info: 'SvelteStatic.Pkg13Transitions02.motionDiags_asUse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.motionDiags_asUse

/-- info: 'SvelteStatic.Pkg13Transitions02.reported_of_motionDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.reported_of_motionDiags

/-- info: 'SvelteStatic.Pkg13Transitions02.check_asUse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.check_asUse

/-- info: 'SvelteStatic.Pkg13Transitions02.accepted_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.accepted_everywhere

/-- info: 'SvelteStatic.Pkg13Transitions02.Examples.read_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.Examples.read_h

/-- info: 'SvelteStatic.Pkg13Transitions02.Examples.segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.Examples.segment

/-- info: 'SvelteStatic.Pkg13Transitions02.Examples.bare_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.Examples.bare_two

/-- info: 'SvelteStatic.Pkg13Transitions02.Examples.bare_lone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.Examples.bare_lone

/-- info: 'SvelteStatic.Pkg13Transitions02.Examples.bare_dynamic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.Examples.bare_dynamic

/-- info: 'SvelteStatic.Pkg13Transitions02.Examples.each_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.Examples.each_plain

/-- info: 'SvelteStatic.Pkg13Transitions02.Examples.frags_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.Examples.frags_h

/-- info: 'SvelteStatic.Pkg13Transitions02.Examples.plain_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg13Transitions02.Examples.plain_p
