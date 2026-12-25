/-
  Annex D.12 (SvelteElements), package "19-custom-elements-02": axiom audit of the files
  `SvelteElements/Pkg19CustomElements02*.lean`. Each `#guard_msgs` fails the build if a theorem
  depends on anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg19CustomElements02Examples

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_nil

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_cons

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_append

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_flatMap

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_map

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_filterMap

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_warn

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.cleanO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.cleanO_none

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.cleanO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.cleanO_some

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.cleanO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.cleanO_map

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_toList_map

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.cleanC_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.cleanC_none

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.cleanC_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.cleanC_some

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.cleanO_bind

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkDuplicates

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.cleanC_checkDeclaredName

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkDollarNames

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkGlobalRefs

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkArguments

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_storeDiags

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkStores

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkDollarSnippets

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkImportsExports

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkMode

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.cleanC_assignCode

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkBinds

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.cleanC_placementCode

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_callDiags

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_walk

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkRunes

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkProps

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkAssignments

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkScriptWarnings

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkNonReactive

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkComponentWide

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_dups

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkAttributeDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkAttributeDuplicates

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkOptionsElement

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_checkAwait

/-- info: 'SvelteElements.Pkg19CustomElements02.Clean.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Clean.clean_directiveDiags

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.nil

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.cons

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.append

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.flatMap

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.map

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.filterMap

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.warn

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.noneO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.noneO

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.someO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.someO

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.noneC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.noneC

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.someC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.someC

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.mapO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.mapO

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.toListMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.toListMap

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.validateFlat_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.validateFlat_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkValue_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkValue_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.foldlM_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.foldlM_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.validate_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.validate_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkCompileOptions_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkCompileOptions_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.validateTagName_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.validateTagName_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.ite_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.ite_error

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.readCustomElement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.readCustomElement_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkRuneUsage_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkRuneUsage_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkCustomElementProps_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkCustomElementProps_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkStructure_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkStructure_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkPlacement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkPlacement_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkAutoClosed_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkAutoClosed_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkElements_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkElements_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.validateBindTarget_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.validateBindTarget_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkBindings_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkBindings_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkTags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkTags_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkCustomRenderer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkCustomRenderer_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkTypeScript_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkTypeScript_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkBidi_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkBidi_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.ignoreWordCode_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.ignoreWordCode_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.wordDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.wordDiags_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.checkIgnoreWords_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.checkIgnoreWords_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.complexDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.complexDiags_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.ruleDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.ruleDiags_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.nodesDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.nodesDiags_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.nodeDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.nodeDiags_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.mem_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.mem_rules

/-- info: 'SvelteElements.Pkg19CustomElements02.XClean.rules_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.XClean.rules_base

/-- info: 'SvelteElements.Pkg19CustomElements02.not_mem_clean' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.not_mem_clean

/-- info: 'SvelteElements.Pkg19CustomElements02.legacyElementDiags_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.legacyElementDiags_split

/-- info: 'SvelteElements.Pkg19CustomElements02.elementDiags_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.elementDiags_split

/-- info: 'SvelteElements.Pkg19CustomElements02.mem_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.mem_elementDiags

/-- info: 'SvelteElements.Pkg19CustomElements02.mem_checkTemplate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.mem_checkTemplate

/-- info: 'SvelteElements.Pkg19CustomElements02.mem_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.mem_checkLegacy

/-- info: 'SvelteElements.Pkg19CustomElements02.mem_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.mem_base

/-- info: 'SvelteElements.Pkg19CustomElements02.slot_deprecated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.slot_deprecated_iff

/-- info: 'SvelteElements.Pkg19CustomElements02.mem_checkAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.mem_checkAll

/-- info: 'SvelteElements.Pkg19CustomElements02.slot_no_deprecation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.slot_no_deprecation

/-- info: 'SvelteElements.Pkg19CustomElements02.slot_conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.slot_conflict_iff

/-- info: 'SvelteElements.Pkg19CustomElements02.slot_and_render_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.slot_and_render_tag

/-- info: 'SvelteElements.Pkg19CustomElements02.ofCompile_ceOption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.ofCompile_ceOption

/-- info: 'SvelteElements.Pkg19CustomElements02.optionsAttr_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.optionsAttr_attr

/-- info: 'SvelteElements.Pkg19CustomElements02.optionsAttr_noAttr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.optionsAttr_noAttr

/-- info: 'SvelteElements.Pkg19CustomElements02.bne_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.bne_null

/-- info: 'SvelteElements.Pkg19CustomElements02.isCustomElement_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.isCustomElement_attr

/-- info: 'SvelteElements.Pkg19CustomElements02.isCustomElement_noAttr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.isCustomElement_noAttr

/-- info: 'SvelteElements.Pkg19CustomElements02.missing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.missing_iff

/-- info: 'SvelteElements.Pkg19CustomElements02.hasTag_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.hasTag_config

/-- info: 'SvelteElements.Pkg19CustomElements02.option_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.option_alone

/-- info: 'SvelteElements.Pkg19CustomElements02.option_alone_define' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.option_alone_define

/-- info: 'SvelteElements.Pkg19CustomElements02.option_alone_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.option_alone_warning

/-- info: 'SvelteElements.Pkg19CustomElements02.null_not_custom_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.null_not_custom_element

/-- info: 'SvelteElements.Pkg19CustomElements02.null_ceAttr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.null_ceAttr

/-- info: 'SvelteElements.Pkg19CustomElements02.null_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.null_ordinary

/-- info: 'SvelteElements.Pkg19CustomElements02.slot_deprecated_checkAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.slot_deprecated_checkAll

/-- info: 'SvelteElements.Pkg19CustomElements02.slot_conflict_checkAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.slot_conflict_checkAll

/-- info: 'SvelteElements.Pkg19CustomElements02.lastOf_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.lastOf_some

/-- info: 'SvelteElements.Pkg19CustomElements02.lastOf_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.lastOf_none

/-- info: 'SvelteElements.Pkg19CustomElements02.lastOf_lastDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.lastOf_lastDecl

/-- info: 'SvelteElements.Pkg19CustomElements02.lastOf_noDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.lastOf_noDecl

/-- info: 'SvelteElements.Pkg19CustomElements02.lastDecl_noDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.lastDecl_noDecl

/-- info: 'SvelteElements.Pkg19CustomElements02.lastDecl_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.lastDecl_unique

/-- info: 'SvelteElements.Pkg19CustomElements02.boolLit_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.boolLit_iff

/-- info: 'SvelteElements.Pkg19CustomElements02.boolBinding_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.boolBinding_iff

/-- info: 'SvelteElements.Pkg19CustomElements02.defOf_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.defOf_listed

/-- info: 'SvelteElements.Pkg19CustomElements02.type_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.type_inferred

/-- info: 'SvelteElements.Pkg19CustomElements02.mem_walkList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.mem_walkList

/-- info: 'SvelteElements.Pkg19CustomElements02.mem_walkDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.mem_walkDecls

/-- info: 'SvelteElements.Pkg19CustomElements02.binds_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.binds_walk

/-- info: 'SvelteElements.Pkg19CustomElements02.topScope' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.topScope

/-- info: 'SvelteElements.Pkg19CustomElements02.declares_topDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.declares_topDecls

/-- info: 'SvelteElements.Pkg19CustomElements02.declares_lastDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.declares_lastDecl

/-- info: 'SvelteElements.Pkg19CustomElements02.topNames_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.topNames_append

/-- info: 'SvelteElements.Pkg19CustomElements02.pattern_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.pattern_names

/-- info: 'SvelteElements.Pkg19CustomElements02.declarators_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.declarators_names

/-- info: 'SvelteElements.Pkg19CustomElements02.fallbacks_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.fallbacks_names

/-- info: 'SvelteElements.Pkg19CustomElements02.fallback_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.fallback_eq

/-- info: 'SvelteElements.Pkg19CustomElements02.fallback_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.fallback_inferred

/-- info: 'SvelteElements.Pkg19CustomElements02.variable_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.variable_inferred

/-- info: 'SvelteElements.Pkg19CustomElements02.module_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.module_inferred

/-- info: 'SvelteElements.Pkg19CustomElements02.not_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.not_inferred

/-- info: 'SvelteElements.Pkg19CustomElements02.inferred_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.inferred_change

/-- info: 'SvelteElements.Pkg19CustomElements02.inferred_connect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.inferred_connect

/-- info: 'SvelteElements.Pkg19CustomElements02.hostComp_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.hostComp_comp

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.attr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.attr_ok

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.noAttr_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.noAttr_ok

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.hasTag_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.hasTag_text

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.hasTag_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.hasTag_object

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.isNull_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.isNull_ok

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.ignores_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.ignores_ok

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.slots_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.slots_ok

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.threw_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.threw_ok

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.define_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.define_ok

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.null_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.null_ok

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.fallback_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.fallback_ok

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.variable_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.variable_ok

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.module_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.module_ok

/-- info: 'SvelteElements.Pkg19CustomElements02.Examples.inferred_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.Examples.inferred_ok

/-- info: 'SvelteElements.Pkg19CustomElements02.setConfig_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.setConfig_find

/-- info: 'SvelteElements.Pkg19CustomElements02.configProps_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.configProps_find

/-- info: 'SvelteElements.Pkg19CustomElements02.evalMod_configOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.evalMod_configOf

/-- info: 'SvelteElements.Pkg19CustomElements02.run_configOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.run_configOf

/-- info: 'SvelteElements.Pkg19CustomElements02.option_alone_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.option_alone_same

/-- info: 'SvelteElements.Pkg19CustomElements02.null_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements02.null_same
