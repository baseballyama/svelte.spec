/-
  Annex D.3 (SvelteStatic), work package 11-bindings-01: axiom audit of the syntax of the bind directive after parsing, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules is listed, in file order.
-/
import SvelteStatic.Pkg11Bindings01Map
import SvelteStatic.Pkg11Bindings01Ctx
import SvelteStatic.Pkg11Bindings01Check
import SvelteStatic.Pkg11Bindings01Element
import SvelteStatic.Pkg11Bindings01Rules
import SvelteStatic.Pkg11Bindings01
import SvelteStatic.Pkg11Bindings01ShortWalk
import SvelteStatic.Pkg11Bindings01Shorthand
import SvelteStatic.Pkg11Bindings01Examples

/-- info: 'SvelteStatic.Pkg11Bindings01.mapNodes_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.mapNodes_eq

/-- info: 'SvelteStatic.Pkg11Bindings01.mapBranches_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.mapBranches_eq

/-- info: 'SvelteStatic.Pkg11Bindings01.mapOpt_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.mapOpt_eq

/-- info: 'SvelteStatic.Pkg11Bindings01.filterMap_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.filterMap_inv

/-- info: 'SvelteStatic.Pkg11Bindings01.flatMap_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.flatMap_inv

/-- info: 'SvelteStatic.Pkg11Bindings01.any_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.any_inv

/-- info: 'SvelteStatic.Pkg11Bindings01.findSome_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.findSome_inv

/-- info: 'SvelteStatic.Pkg11Bindings01.item_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.item_inv

/-- info: 'SvelteStatic.Pkg11Bindings01.inv_of_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.inv_of_other

/-- info: 'SvelteStatic.Pkg11Bindings01.letBindings_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.letBindings_map

/-- info: 'SvelteStatic.Pkg11Bindings01.attrNames_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.attrNames_map

/-- info: 'SvelteStatic.Pkg11Bindings01.hasSlotAttr_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.hasSlotAttr_map

/-- info: 'SvelteStatic.Pkg11Bindings01.nodeDecls_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.nodeDecls_map

/-- info: 'SvelteStatic.Pkg11Bindings01.fragDecls_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.fragDecls_map

/-- info: 'SvelteStatic.Pkg11Bindings01.nodeSignificant_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.nodeSignificant_map

/-- info: 'SvelteStatic.Pkg11Bindings01.significant_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.significant_length

/-- info: 'SvelteStatic.Pkg11Bindings01.plainFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.plainFrame_map

/-- info: 'SvelteStatic.Pkg11Bindings01.eachFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.eachFrame_map

/-- info: 'SvelteStatic.Pkg11Bindings01.snippetFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.snippetFrame_map

/-- info: 'SvelteStatic.Pkg11Bindings01.awaitFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.awaitFrame_map

/-- info: 'SvelteStatic.Pkg11Bindings01.visitNodes_cons_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.visitNodes_cons_map

/-- info: 'SvelteStatic.Pkg11Bindings01.visitNodes_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.visitNodes_map

/-- info: 'SvelteStatic.Pkg11Bindings01.visitNode_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.visitNode_map

/-- info: 'SvelteStatic.Pkg11Bindings01.visitBranches_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.visitBranches_map

/-- info: 'SvelteStatic.Pkg11Bindings01.visitElse_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.visitElse_map

/-- info: 'SvelteStatic.Pkg11Bindings01.visitPending_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.visitPending_map

/-- info: 'SvelteStatic.Pkg11Bindings01.visitEachElse_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.visitEachElse_map

/-- info: 'SvelteStatic.Pkg11Bindings01.visitClause_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.visitClause_map

/-- info: 'SvelteStatic.Pkg11Bindings01.topSnippetFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.topSnippetFrame_map

/-- info: 'SvelteStatic.Pkg11Bindings01.instanceFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.instanceFrame_map

/-- info: 'SvelteStatic.Pkg11Bindings01.rootEnv_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.rootEnv_map

/-- info: 'SvelteStatic.Pkg11Bindings01.fragVisits_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.fragVisits_map

/-- info: 'SvelteStatic.Pkg11Bindings01.flatMap_visits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.flatMap_visits

/-- info: 'SvelteStatic.Pkg11Bindings01.flatMap_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.flatMap_nodes

/-- info: 'SvelteStatic.Pkg11Bindings01.filterMap_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.filterMap_nodes

/-- info: 'SvelteStatic.Pkg11Bindings01.any_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.any_nodes

/-- info: 'SvelteStatic.Pkg11Bindings01.all_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.all_nodes

/-- info: 'SvelteStatic.Pkg11Bindings01.isEmpty_nodes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isEmpty_nodes

/-- info: 'SvelteStatic.Pkg11Bindings01.nodeFrags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.nodeFrags_map

/-- info: 'SvelteStatic.Pkg11Bindings01.fragOccs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.fragOccs_map

/-- info: 'SvelteStatic.Pkg11Bindings01.nameRefs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.nameRefs_map

/-- info: 'SvelteStatic.Pkg11Bindings01.rootSnippets_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.rootSnippets_map

/-- info: 'SvelteStatic.Pkg11Bindings01.mapSnippet_name' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.mapSnippet_name

/-- info: 'SvelteStatic.Pkg11Bindings01.mapSnippet_span' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.mapSnippet_span

/-- info: 'SvelteStatic.Pkg11Bindings01.isExportableSnippet_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isExportableSnippet_map

/-- info: 'SvelteStatic.Pkg11Bindings01.templateRefOccs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.templateRefOccs_map

/-- info: 'SvelteStatic.Pkg11Bindings01.moduleSnippetFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.moduleSnippetFrame_map

/-- info: 'SvelteStatic.Pkg11Bindings01.refOccs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.refOccs_map

/-- info: 'SvelteStatic.Pkg11Bindings01.classRefOccs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.classRefOccs_map

/-- info: 'SvelteStatic.Pkg11Bindings01.effectiveRunes_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.effectiveRunes_map

/-- info: 'SvelteStatic.Pkg11Bindings01.isStoreSubscription_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isStoreSubscription_map

/-- info: 'SvelteStatic.Pkg11Bindings01.isStoreCandidate_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isStoreCandidate_map

/-- info: 'SvelteStatic.Pkg11Bindings01.isFreeRune_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isFreeRune_map

/-- info: 'SvelteStatic.Pkg11Bindings01.determineMode_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.determineMode_map

/-- info: 'SvelteStatic.Pkg11Bindings01.isUnmarked_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isUnmarked_map

/-- info: 'SvelteStatic.Pkg11Bindings01.mkCtx_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.mkCtx_map

/-- info: 'SvelteStatic.Pkg11Bindings01.storeDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.storeDiags_map

/-- info: 'SvelteStatic.Pkg11Bindings01.storeNames_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.storeNames_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkStores_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkStores_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkDuplicates_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkDuplicates_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkDollarSnippets_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkDollarSnippets_map

/-- info: 'SvelteStatic.Pkg11Bindings01.memberRoot_syn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.memberRoot_syn

/-- info: 'SvelteStatic.Pkg11Bindings01.memberRoot_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.memberRoot_map

/-- info: 'SvelteStatic.Pkg11Bindings01.beq_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.beq_bind

/-- info: 'SvelteStatic.Pkg11Bindings01.bindingRune_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.bindingRune_map

/-- info: 'SvelteStatic.Pkg11Bindings01.bindTarget_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.bindTarget_map

/-- info: 'SvelteStatic.Pkg11Bindings01.binds_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.binds_map

/-- info: 'SvelteStatic.Pkg11Bindings01.binds_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.binds_kind

/-- info: 'SvelteStatic.Pkg11Bindings01.flatMap_congr'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.flatMap_congr'

/-- info: 'SvelteStatic.Pkg11Bindings01.any_congr'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.any_congr'

/-- info: 'SvelteStatic.Pkg11Bindings01.filterMap_congr'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.filterMap_congr'

/-- info: 'SvelteStatic.Pkg11Bindings01.reassigned_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reassigned_map

/-- info: 'SvelteStatic.Pkg11Bindings01.assignCode_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.assignCode_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkBinds_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkBinds_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkAwait_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkAwait_map

/-- info: 'SvelteStatic.Pkg11Bindings01.filterMap_visits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.filterMap_visits

/-- info: 'SvelteStatic.Pkg11Bindings01.checkImportsExports_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkImportsExports_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkMode_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkMode_map

/-- info: 'SvelteStatic.Pkg11Bindings01.runeRefs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.runeRefs_map

/-- info: 'SvelteStatic.Pkg11Bindings01.attributes_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.attributes_map

/-- info: 'SvelteStatic.Pkg11Bindings01.options_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.options_any

/-- info: 'SvelteStatic.Pkg11Bindings01.options_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.options_filterMap

/-- info: 'SvelteStatic.Pkg11Bindings01.options_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.options_flatMap

/-- info: 'SvelteStatic.Pkg11Bindings01.elements_visits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.elements_visits

/-- info: 'SvelteStatic.Pkg11Bindings01.runeDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.runeDiags_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkRunes_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkRunes_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkProps_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkProps_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkNonReactive_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkNonReactive_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkAttributeDuplicates_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkAttributeDuplicates_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkOptionsElement_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkOptionsElement_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkScriptWarnings_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkScriptWarnings_map

/-- info: 'SvelteStatic.Pkg11Bindings01.mapD_kind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.mapD_kind

/-- info: 'SvelteStatic.Pkg11Bindings01.mapD_name' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.mapD_name

/-- info: 'SvelteStatic.Pkg11Bindings01.mapD_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.mapD_inv

/-- info: 'SvelteStatic.Pkg11Bindings01.dirs_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.dirs_map

/-- info: 'SvelteStatic.Pkg11Bindings01.filterMap_dirs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.filterMap_dirs

/-- info: 'SvelteStatic.Pkg11Bindings01.flatMap_dirs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.flatMap_dirs

/-- info: 'SvelteStatic.Pkg11Bindings01.count_dirs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.count_dirs

/-- info: 'SvelteStatic.Pkg11Bindings01.bindNamed_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.bindNamed_dirs

/-- info: 'SvelteStatic.Pkg11Bindings01.isEmpty_attrs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isEmpty_attrs

/-- info: 'SvelteStatic.Pkg11Bindings01.attrValueOf_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.attrValueOf_map

/-- info: 'SvelteStatic.Pkg11Bindings01.isSlotElement_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isSlotElement_map

/-- info: 'SvelteStatic.Pkg11Bindings01.childSlotText_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.childSlotText_map

/-- info: 'SvelteStatic.Pkg11Bindings01.children_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.children_map

/-- info: 'SvelteStatic.Pkg11Bindings01.form_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.form_map

/-- info: 'SvelteStatic.Pkg11Bindings01.name_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.name_map

/-- info: 'SvelteStatic.Pkg11Bindings01.span_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.span_map

/-- info: 'SvelteStatic.Pkg11Bindings01.visitAncestors_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.visitAncestors_map

/-- info: 'SvelteStatic.Pkg11Bindings01.visitKind_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.visitKind_map

/-- info: 'SvelteStatic.Pkg11Bindings01.isSlotElement_map'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isSlotElement_map'

/-- info: 'SvelteStatic.Pkg11Bindings01.any_nodes'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.any_nodes'

/-- info: 'SvelteStatic.Pkg11Bindings01.all_nodes'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.all_nodes'

/-- info: 'SvelteStatic.Pkg11Bindings01.snippets_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.snippets_map

/-- info: 'SvelteStatic.Pkg11Bindings01.filterMap_snippets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.filterMap_snippets

/-- info: 'SvelteStatic.Pkg11Bindings01.any_snippets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.any_snippets

/-- info: 'SvelteStatic.Pkg11Bindings01.isTitleElement_map'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isTitleElement_map'

/-- info: 'SvelteStatic.Pkg11Bindings01.isCustomElement_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isCustomElement_map

/-- info: 'SvelteStatic.Pkg11Bindings01.directiveDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.directiveDiags_map

/-- info: 'SvelteStatic.Pkg11Bindings01.legacyElementDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.legacyElementDiags_map

/-- info: 'SvelteStatic.Pkg11Bindings01.isRegularLike_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isRegularLike_map

/-- info: 'SvelteStatic.Pkg11Bindings01.isComponentLike_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isComponentLike_map

/-- info: 'SvelteStatic.Pkg11Bindings01.thisAttribute_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.thisAttribute_map

/-- info: 'SvelteStatic.Pkg11Bindings01.elementDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.elementDiags_map

/-- info: 'SvelteStatic.Pkg11Bindings01.nodeIgnores_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.nodeIgnores_map

/-- info: 'SvelteStatic.Pkg11Bindings01.fragmentDiags_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.fragmentDiags_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkComponentWide_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkComponentWide_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkTemplate_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkTemplate_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkLegacy_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkLegacy_map

/-- info: 'SvelteStatic.Pkg11Bindings01.base_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.base_map

/-- info: 'SvelteStatic.Pkg11Bindings01.withRef_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.withRef_map

/-- info: 'SvelteStatic.Pkg11Bindings01.checkClassNames_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkClassNames_map

/-- info: 'SvelteStatic.Pkg11Bindings01.nodeSpan_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.nodeSpan_map

/-- info: 'SvelteStatic.Pkg11Bindings01.scriptIgnoreComment_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.scriptIgnoreComment_map

/-- info: 'SvelteStatic.Pkg11Bindings01.suppressed_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.suppressed_map

/-- info: 'SvelteStatic.Pkg11Bindings01.check_mapBind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.check_mapBind

/-- info: 'SvelteStatic.Pkg11Bindings01.bindTarget_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.bindTarget_ctx

/-- info: 'SvelteStatic.Pkg11Bindings01.checkBinds_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkBinds_codes

/-- info: 'SvelteStatic.Pkg11Bindings01.checkBinds_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkBinds_target

/-- info: 'SvelteStatic.Pkg11Bindings01.reassigned_noSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reassigned_noSpan

/-- info: 'SvelteStatic.Pkg11Bindings01.reassigned_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reassigned_target

/-- info: 'SvelteStatic.Pkg11Bindings01.codes_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.codes_eq

/-- info: 'SvelteStatic.Pkg11Bindings01.filterMap_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.filterMap_length

/-- info: 'SvelteStatic.Pkg11Bindings01.checkAwait_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkAwait_target

/-- info: 'SvelteStatic.Pkg11Bindings01.keeps_modifiers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.keeps_modifiers

/-- info: 'SvelteStatic.Pkg11Bindings01.check_modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.check_modifiers

/-- info: 'SvelteStatic.Pkg11Bindings01.accessors_modifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.accessors_modifiers

/-- info: 'SvelteStatic.Pkg11Bindings01.unquote_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.unquote_cases

/-- info: 'SvelteStatic.Pkg11Bindings01.keeps_unquote' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.keeps_unquote

/-- info: 'SvelteStatic.Pkg11Bindings01.check_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.check_quoted

/-- info: 'SvelteStatic.Pkg11Bindings01.accessors_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.accessors_quoted

/-- info: 'SvelteStatic.Pkg11Bindings01.longhand_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.longhand_cases

/-- info: 'SvelteStatic.Pkg11Bindings01.eraseTs_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.eraseTs_ident

/-- info: 'SvelteStatic.Pkg11Bindings01.keeps_longhand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.keeps_longhand

/-- info: 'SvelteStatic.Pkg11Bindings01.sameRules_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.sameRules_of

/-- info: 'SvelteStatic.Pkg11Bindings01.shorthand_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.shorthand_rules

/-- info: 'SvelteStatic.Pkg11Bindings01.accessors_shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.accessors_shorthand

/-- info: 'SvelteStatic.Pkg11Bindings01.shorthand_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.shorthand_place

/-- info: 'SvelteStatic.Pkg11Bindings01.shorthand_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.shorthand_reference

/-- info: 'SvelteStatic.Pkg11Bindings01.readsOp_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.readsOp_total

/-- info: 'SvelteStatic.Pkg11Bindings01.readsOps_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.readsOps_total

/-- info: 'SvelteStatic.Pkg11Bindings01.reads_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reads_total

/-- info: 'SvelteStatic.Pkg11Bindings01.strip_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.strip_erase

/-- info: 'SvelteStatic.Pkg11Bindings01.opStrip_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.opStrip_erase

/-- info: 'SvelteStatic.Pkg11Bindings01.strip_not_ts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.strip_not_ts

/-- info: 'SvelteStatic.Pkg11Bindings01.opStrip_not_ts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.opStrip_not_ts

/-- info: 'SvelteStatic.Pkg11Bindings01.root_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.root_erase

/-- info: 'SvelteStatic.Pkg11Bindings01.target_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.target_erase

/-- info: 'SvelteStatic.Pkg11Bindings01.opAwaits_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.opAwaits_erase

/-- info: 'SvelteStatic.Pkg11Bindings01.awaits_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.awaits_erase

/-- info: 'SvelteStatic.Pkg11Bindings01.eval_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.eval_erase

/-- info: 'SvelteStatic.Pkg11Bindings01.assign_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.assign_erase

/-- info: 'SvelteStatic.Pkg11Bindings01.reads_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reads_erase

/-- info: 'SvelteStatic.Pkg11Bindings01.readsOp_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.readsOp_erase

/-- info: 'SvelteStatic.Pkg11Bindings01.reads_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reads_root

/-- info: 'SvelteStatic.Pkg11Bindings01.reads_ops_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reads_ops_length

/-- info: 'SvelteStatic.Pkg11Bindings01.noSpan_member' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.noSpan_member

/-- info: 'SvelteStatic.Pkg11Bindings01.reads_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reads_target

/-- info: 'SvelteStatic.Pkg11Bindings01.reads_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reads_op

/-- info: 'SvelteStatic.Pkg11Bindings01.reads_ops_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reads_ops_any

/-- info: 'SvelteStatic.Pkg11Bindings01.reads_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reads_await

/-- info: 'SvelteStatic.Pkg11Bindings01.reads_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reads_eval

/-- info: 'SvelteStatic.Pkg11Bindings01.reads_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reads_assign

/-- info: 'SvelteStatic.Pkg11Bindings01.invalid_of_single' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.invalid_of_single

/-- info: 'SvelteStatic.Pkg11Bindings01.keeps_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.keeps_erasure

/-- info: 'SvelteStatic.Pkg11Bindings01.ts_erasure_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.ts_erasure_rules

/-- info: 'SvelteStatic.Pkg11Bindings01.bindingExpression_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.bindingExpression_of

/-- info: 'SvelteStatic.Pkg11Bindings01.ts_erasure_accessors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.ts_erasure_accessors

/-- info: 'SvelteStatic.Pkg11Bindings01.ts_erasure_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.ts_erasure_ident

/-- info: 'SvelteStatic.Pkg11Bindings01.ts_erasure_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.ts_erasure_member

/-- info: 'SvelteStatic.Pkg11Bindings01.runBinds_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.runBinds_congr

/-- info: 'SvelteStatic.Pkg11Bindings01.runBinds_syntax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.runBinds_syntax

/-- info: 'SvelteStatic.Pkg11Bindings01.runBinds_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.runBinds_erasure

/-- info: 'SvelteStatic.Pkg11Bindings01.lookup_put' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.lookup_put

/-- info: 'SvelteStatic.Pkg11Bindings01.flatMap_append_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.flatMap_append_perm

/-- info: 'SvelteStatic.Pkg11Bindings01.flatMap_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.flatMap_perm

/-- info: 'SvelteStatic.Pkg11Bindings01.flatMap_flatMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.flatMap_flatMap

/-- info: 'SvelteStatic.Pkg11Bindings01.sameRefs_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.sameRefs_append

/-- info: 'SvelteStatic.Pkg11Bindings01.longhand_name' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.longhand_name

/-- info: 'SvelteStatic.Pkg11Bindings01.longhand_kind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.longhand_kind

/-- info: 'SvelteStatic.Pkg11Bindings01.longhand_nameSpan' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.longhand_nameSpan

/-- info: 'SvelteStatic.Pkg11Bindings01.longhand_keeps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.longhand_keeps

/-- info: 'SvelteStatic.Pkg11Bindings01.attrFrags_long' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.attrFrags_long

/-- info: 'SvelteStatic.Pkg11Bindings01.nodeFrags_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.nodeFrags_other

/-- info: 'SvelteStatic.Pkg11Bindings01.nodeFrags_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.nodeFrags_long

/-- info: 'SvelteStatic.Pkg11Bindings01.instanceEnv_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.instanceEnv_map

/-- info: 'SvelteStatic.Pkg11Bindings01.frags_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.frags_long

/-- info: 'SvelteStatic.Pkg11Bindings01.nameRefs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.nameRefs_eq

/-- info: 'SvelteStatic.Pkg11Bindings01.item_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.item_long

/-- info: 'SvelteStatic.Pkg11Bindings01.node_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.node_long

/-- info: 'SvelteStatic.Pkg11Bindings01.refs_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.refs_long

/-- info: 'SvelteStatic.Pkg11Bindings01.script_refs_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.script_refs_long

/-- info: 'SvelteStatic.Pkg11Bindings01.SameDiags.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.SameDiags.refl

/-- info: 'SvelteStatic.Pkg11Bindings01.SameDiags.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.SameDiags.of_eq

/-- info: 'SvelteStatic.Pkg11Bindings01.SameDiags.of_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.SameDiags.of_perm

/-- info: 'SvelteStatic.Pkg11Bindings01.SameDiags.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.SameDiags.append

/-- info: 'SvelteStatic.Pkg11Bindings01.SameDiags.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.SameDiags.trans

/-- info: 'SvelteStatic.Pkg11Bindings01.SameDiags.codes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.SameDiags.codes

/-- info: 'SvelteStatic.Pkg11Bindings01.SameDiags.filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.SameDiags.filter

/-- info: 'SvelteStatic.Pkg11Bindings01.same_errors' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_errors

/-- info: 'SvelteStatic.Pkg11Bindings01.mem_nodup_eraseDups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.mem_nodup_eraseDups

/-- info: 'SvelteStatic.Pkg11Bindings01.eraseDups_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.eraseDups_perm

/-- info: 'SvelteStatic.Pkg11Bindings01.same_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_map

/-- info: 'SvelteStatic.Pkg11Bindings01.same_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_filterMap

/-- info: 'SvelteStatic.Pkg11Bindings01.same_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_flatMap

/-- info: 'SvelteStatic.Pkg11Bindings01.same_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_filter

/-- info: 'SvelteStatic.Pkg11Bindings01.perm_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.perm_any

/-- info: 'SvelteStatic.Pkg11Bindings01.perm_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.perm_all

/-- info: 'SvelteStatic.Pkg11Bindings01.same_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_any

/-- info: 'SvelteStatic.Pkg11Bindings01.same_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_all

/-- info: 'SvelteStatic.Pkg11Bindings01.same_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_length

/-- info: 'SvelteStatic.Pkg11Bindings01.exportable_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.exportable_same

/-- info: 'SvelteStatic.Pkg11Bindings01.templateRefs_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.templateRefs_long

/-- info: 'SvelteStatic.Pkg11Bindings01.snippetFrame_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.snippetFrame_long

/-- info: 'SvelteStatic.Pkg11Bindings01.refOccs_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.refOccs_long

/-- info: 'SvelteStatic.Pkg11Bindings01.scriptRefs_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.scriptRefs_long

/-- info: 'SvelteStatic.Pkg11Bindings01.classRefs_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.classRefs_long

/-- info: 'SvelteStatic.Pkg11Bindings01.any_eq_flatMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.any_eq_flatMap

/-- info: 'SvelteStatic.Pkg11Bindings01.determineMode_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.determineMode_long

/-- info: 'SvelteStatic.Pkg11Bindings01.isUnmarked_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isUnmarked_long

/-- info: 'SvelteStatic.Pkg11Bindings01.filterMap_eq_flatMap'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.filterMap_eq_flatMap'

/-- info: 'SvelteStatic.Pkg11Bindings01.filter_eq_flatMap'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.filter_eq_flatMap'

/-- info: 'SvelteStatic.Pkg11Bindings01.isStoreSub_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.isStoreSub_norm

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkDuplicates

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkDollarNames

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkArguments

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkAssignments

/-- info: 'SvelteStatic.Pkg11Bindings01.same_isEmpty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_isEmpty

/-- info: 'SvelteStatic.Pkg11Bindings01.same_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_storeDiags

/-- info: 'SvelteStatic.Pkg11Bindings01.same_storeNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_storeNames

/-- info: 'SvelteStatic.Pkg11Bindings01.SameDiags.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.SameDiags.flatMap

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkStores

/-- info: 'SvelteStatic.Pkg11Bindings01.same_warnings' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_warnings

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg11Bindings01.same_bindTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_bindTarget

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkBinds

/-- info: 'SvelteStatic.Pkg11Bindings01.same_reassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_reassigned

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkImportsExports

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkMode

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkAwait

/-- info: 'SvelteStatic.Pkg11Bindings01.runeDiags_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.runeDiags_norm

/-- info: 'SvelteStatic.Pkg11Bindings01.runeDiags_withRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.runeDiags_withRefs

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkRunes

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkProps

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkNonReactive

/-- info: 'SvelteStatic.Pkg11Bindings01.same_stmtRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_stmtRefs

/-- info: 'SvelteStatic.Pkg11Bindings01.same_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_checkLegacy

/-- info: 'SvelteStatic.Pkg11Bindings01.same_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_base

/-- info: 'SvelteStatic.Pkg11Bindings01.mkCtx_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.mkCtx_long

/-- info: 'SvelteStatic.Pkg11Bindings01.same_mkCtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.same_mkCtx

/-- info: 'SvelteStatic.Pkg11Bindings01.bindTarget_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.bindTarget_long

/-- info: 'SvelteStatic.Pkg11Bindings01.reassigned_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.reassigned_long

/-- info: 'SvelteStatic.Pkg11Bindings01.checkBinds_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkBinds_long

/-- info: 'SvelteStatic.Pkg11Bindings01.checkAwait_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkAwait_long

/-- info: 'SvelteStatic.Pkg11Bindings01.checkImportsExports_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkImportsExports_long

/-- info: 'SvelteStatic.Pkg11Bindings01.checkMode_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkMode_long

/-- info: 'SvelteStatic.Pkg11Bindings01.checkNonReactive_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkNonReactive_long

/-- info: 'SvelteStatic.Pkg11Bindings01.checkLegacy_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.checkLegacy_long

/-- info: 'SvelteStatic.Pkg11Bindings01.base_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.base_long

/-- info: 'SvelteStatic.Pkg11Bindings01.base_shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.base_shorthand

/-- info: 'SvelteStatic.Pkg11Bindings01.suppressed_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.suppressed_long

/-- info: 'SvelteStatic.Pkg11Bindings01.suppressed_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.suppressed_key

/-- info: 'SvelteStatic.Pkg11Bindings01.check_shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.check_shorthand

/-- info: 'SvelteStatic.Pkg11Bindings01.check_shorthand_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.check_shorthand_codes

/-- info: 'SvelteStatic.Pkg11Bindings01.errors_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.errors_nil

/-- info: 'SvelteStatic.Pkg11Bindings01.check_shorthand_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.check_shorthand_accepted

/-- info: 'SvelteStatic.Pkg11Bindings01.Examples.reads_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.Examples.reads_value

/-- info: 'SvelteStatic.Pkg11Bindings01.Examples.reads_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.Examples.reads_member

/-- info: 'SvelteStatic.Pkg11Bindings01.Examples.erases_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.Examples.erases_value

/-- info: 'SvelteStatic.Pkg11Bindings01.Examples.erases_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.Examples.erases_member

/-- info: 'SvelteStatic.Pkg11Bindings01.Examples.parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.Examples.parts

/-- info: 'SvelteStatic.Pkg11Bindings01.Examples.identAnswers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.Examples.identAnswers

/-- info: 'SvelteStatic.Pkg11Bindings01.longhand_this' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.longhand_this

/-- info: 'SvelteStatic.Pkg11Bindings01.contentFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg11Bindings01.contentFrame_map

/-- info: 'SvelteStatic.Pkg11Bindings01.bare_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings01.bare_erase

/-- info: 'SvelteStatic.Pkg11Bindings01.bare_not' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings01.bare_not

/-- info: 'SvelteStatic.Pkg11Bindings01.reads_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg11Bindings01.reads_bare
