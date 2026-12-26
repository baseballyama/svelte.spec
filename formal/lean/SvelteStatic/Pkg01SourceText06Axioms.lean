/-
  Annex D.3 (SvelteStatic), work package 01-source-text-06: the axioms that the theorems of the package
  depend on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`. Every theorem of the modules is listed, in file order.
-/
import SvelteStatic.Pkg01SourceText06Examples

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_nil

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_cons

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_append

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_flatMap

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_map

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_filterMap

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_warn

/-- info: 'SvelteStatic.Pkg01SourceText06.cleanO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.cleanO_none

/-- info: 'SvelteStatic.Pkg01SourceText06.cleanO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.cleanO_some

/-- info: 'SvelteStatic.Pkg01SourceText06.cleanO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.cleanO_map

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_toList_map

/-- info: 'SvelteStatic.Pkg01SourceText06.cleanC_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.cleanC_none

/-- info: 'SvelteStatic.Pkg01SourceText06.cleanC_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.cleanC_some

/-- info: 'SvelteStatic.Pkg01SourceText06.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.cleanO_bind

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg01SourceText06.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkArguments

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_storeDiags

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkStores

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg01SourceText06.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkBinds

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkAwait

/-- info: 'SvelteStatic.Pkg01SourceText06.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_callDiags

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_walk

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkRunes

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkProps

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkMode

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkAttributeDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_dups

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_elementDiags

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_fragmentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_fragmentDiags

/-- info: 'SvelteStatic.Pkg01SourceText06.clean_checkTemplate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.clean_checkTemplate

/-- info: 'SvelteStatic.Pkg01SourceText06.X.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.nil

/-- info: 'SvelteStatic.Pkg01SourceText06.X.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.cons

/-- info: 'SvelteStatic.Pkg01SourceText06.X.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.append

/-- info: 'SvelteStatic.Pkg01SourceText06.X.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.flatMap

/-- info: 'SvelteStatic.Pkg01SourceText06.X.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.map

/-- info: 'SvelteStatic.Pkg01SourceText06.X.filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.filterMap

/-- info: 'SvelteStatic.Pkg01SourceText06.X.warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.warn

/-- info: 'SvelteStatic.Pkg01SourceText06.X.noneO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.noneO

/-- info: 'SvelteStatic.Pkg01SourceText06.X.someO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.someO

/-- info: 'SvelteStatic.Pkg01SourceText06.X.noneC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.noneC

/-- info: 'SvelteStatic.Pkg01SourceText06.X.someC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.someC

/-- info: 'SvelteStatic.Pkg01SourceText06.X.mapO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.mapO

/-- info: 'SvelteStatic.Pkg01SourceText06.X.toListMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.toListMap

/-- info: 'SvelteStatic.Pkg01SourceText06.X.validateFlat_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.validateFlat_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkValue_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkValue_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.foldlM_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.foldlM_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.validate_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.validate_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkCompileOptions_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkCompileOptions_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.validateTagName_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.validateTagName_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.ite_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.ite_error

/-- info: 'SvelteStatic.Pkg01SourceText06.X.readCustomElement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.readCustomElement_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkOptionsAttributes_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkOptionsAttributes_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkCustomElementProps_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkCustomElementProps_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkPlacement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkPlacement_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkAutoClosed_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkAutoClosed_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkElements_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkElements_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.validateBindTarget_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.validateBindTarget_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkBindings_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkBindings_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkRuneUsage_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkRuneUsage_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkTags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkTags_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkCustomRenderer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkCustomRenderer_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkTypeScript_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkTypeScript_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkBidi_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkBidi_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.ignoreWordCode_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.ignoreWordCode_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.wordDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.wordDiags_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.checkIgnoreWords_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.checkIgnoreWords_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.complexDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.complexDiags_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.ruleDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.ruleDiags_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.nodesDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.nodesDiags_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.X.nodeDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.X.nodeDiags_clean

/-- info: 'SvelteStatic.Pkg01SourceText06.append_of_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.append_of_nil

/-- info: 'SvelteStatic.Pkg01SourceText06.sheets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.sheets

/-- info: 'SvelteStatic.Pkg01SourceText06.mem_only' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.mem_only

/-- info: 'SvelteStatic.Pkg01SourceText06.only_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.only_append

/-- info: 'SvelteStatic.Pkg01SourceText06.only_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.only_nil

/-- info: 'SvelteStatic.Pkg01SourceText06.only_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.only_filter

/-- info: 'SvelteStatic.Pkg01SourceText06.only_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.only_keep

/-- info: 'SvelteStatic.Pkg01SourceText06.pick_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.pick_filter

/-- info: 'SvelteStatic.Pkg01SourceText06.pick_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.pick_keep

/-- info: 'SvelteStatic.Pkg01SourceText06.pick_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.pick_nil

/-- info: 'SvelteStatic.Pkg01SourceText06.pick_checkIgnores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.pick_checkIgnores

/-- info: 'SvelteStatic.Pkg01SourceText06.ofX_code' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.ofX_code

/-- info: 'SvelteStatic.Pkg01SourceText06.only_checkIgnores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.only_checkIgnores

/-- info: 'SvelteStatic.Pkg01SourceText06.checkStructure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.checkStructure_eq

/-- info: 'SvelteStatic.Pkg01SourceText06.structureErrors_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.structureErrors_code

/-- info: 'SvelteStatic.Pkg01SourceText06.structure_checkIgnores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.structure_checkIgnores

/-- info: 'SvelteStatic.Pkg01SourceText06.only_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.only_ext

/-- info: 'SvelteStatic.Pkg01SourceText06.watched_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.watched_iff

/-- info: 'SvelteStatic.Pkg01SourceText06.only_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.only_base

/-- info: 'SvelteStatic.Pkg01SourceText06.nodeDecls_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.nodeDecls_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.fragDecls_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.fragDecls_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.plainFrame_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.plainFrame_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.contentFrame_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.contentFrame_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.same_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.same_append

/-- info: 'SvelteStatic.Pkg01SourceText06.same_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.same_cons

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_node

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_nodes

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_element

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_if

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_branches

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_branch

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_else' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_else

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_each

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_eachElse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_eachElse

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_await

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_pending

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_clause

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_key

/-- info: 'SvelteStatic.Pkg01SourceText06.walk_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.walk_snippet

/-- info: 'SvelteStatic.Pkg01SourceText06.rootEnv_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.rootEnv_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.fragVisits_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.fragVisits_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.flatMap_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.flatMap_same

/-- info: 'SvelteStatic.Pkg01SourceText06.nodeFrags_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.nodeFrags_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.topSnippetFrame_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.topSnippetFrame_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.fragOccs_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.fragOccs_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.nameRefs_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.nameRefs_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.templateRefOccs_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.templateRefOccs_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.rootSnippets_mute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.rootSnippets_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.muteSnippet_keeps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.muteSnippet_keeps

/-- info: 'SvelteStatic.Pkg01SourceText06.exportable_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.exportable_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.moduleSnippetFrame_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.moduleSnippetFrame_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.refOccs_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.refOccs_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.determineMode_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.determineMode_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.rulesCtx_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.rulesCtx_mode

/-- info: 'SvelteStatic.Pkg01SourceText06.rulesCtx_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.rulesCtx_runes

/-- info: 'SvelteStatic.Pkg01SourceText06.mem_drop_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.mem_drop_one

/-- info: 'SvelteStatic.Pkg01SourceText06.mem_drop_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.mem_drop_filter

/-- info: 'SvelteStatic.Pkg01SourceText06.mem_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.mem_ext

/-- info: 'SvelteStatic.Pkg01SourceText06.mem_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.mem_errors

/-- info: 'SvelteStatic.Pkg01SourceText06.isModule_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.isModule_iff

/-- info: 'SvelteStatic.Pkg01SourceText06.script_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.script_duplicate

/-- info: 'SvelteStatic.Pkg01SourceText06.script_duplicate_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.script_duplicate_count

/-- info: 'SvelteStatic.Pkg01SourceText06.style_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.style_duplicate

/-- info: 'SvelteStatic.Pkg01SourceText06.style_duplicate_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.style_duplicate_count

/-- info: 'SvelteStatic.Pkg01SourceText06.nested_style_no_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.nested_style_no_count

/-- info: 'SvelteStatic.Pkg01SourceText06.script_reserved_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.script_reserved_attribute

/-- info: 'SvelteStatic.Pkg01SourceText06.script_module_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.script_module_value

/-- info: 'SvelteStatic.Pkg01SourceText06.script_context_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.script_context_value

/-- info: 'SvelteStatic.Pkg01SourceText06.inTemplate_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.inTemplate_mute

/-- info: 'SvelteStatic.Pkg01SourceText06.attribute_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.attribute_duplicate

/-- info: 'SvelteStatic.Pkg01SourceText06.Fails.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.Fails.unique

/-- info: 'SvelteStatic.Pkg01SourceText06.mem_attrErrors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.mem_attrErrors

/-- info: 'SvelteStatic.Pkg01SourceText06.fails_code' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.fails_code

/-- info: 'SvelteStatic.Pkg01SourceText06.find_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.find_attrs

/-- info: 'SvelteStatic.Pkg01SourceText06.attribute_check_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.attribute_check_order

/-- info: 'SvelteStatic.Pkg01SourceText06.script_unknown_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.script_unknown_attribute

/-- info: 'SvelteStatic.Pkg01SourceText06.svelte_ignore_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.svelte_ignore_parse

/-- info: 'SvelteStatic.Pkg01SourceText06.outsideB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.outsideB_iff

/-- info: 'SvelteStatic.Pkg01SourceText06.no_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.no_template

/-- info: 'SvelteStatic.Pkg01SourceText06.outside_not_suppressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.outside_not_suppressed

/-- info: 'SvelteStatic.Pkg01SourceText06.script_context_deprecated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.script_context_deprecated

/-- info: 'SvelteStatic.Pkg01SourceText06.script_context_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.script_context_legacy

/-- info: 'SvelteStatic.Pkg01SourceText06.inCodeB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.inCodeB_iff

/-- info: 'SvelteStatic.Pkg01SourceText06.script_svelte_ignore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.script_svelte_ignore

/-- info: 'SvelteStatic.Pkg01SourceText06.script_svelte_ignore_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.script_svelte_ignore_all

/-- info: 'SvelteStatic.Pkg01SourceText06.Separated.none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.Separated.none

/-- info: 'SvelteStatic.Pkg01SourceText06.separated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.separated_iff

/-- info: 'SvelteStatic.Pkg01SourceText06.svelte_ignore_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.svelte_ignore_scope

/-- info: 'SvelteStatic.Pkg01SourceText06.svelte_ignore_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.svelte_ignore_nearest

/-- info: 'SvelteStatic.Pkg01SourceText06.genAttr_name' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.genAttr_name

/-- info: 'SvelteStatic.Pkg01SourceText06.genAttr_value' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.genAttr_value

/-- info: 'SvelteStatic.Pkg01SourceText06.genAttr_fun' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.genAttr_fun

/-- info: 'SvelteStatic.Pkg01SourceText06.gen_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.gen_module

/-- info: 'SvelteStatic.Pkg01SourceText06.gen_flat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.gen_flat

/-- info: 'SvelteStatic.Pkg01SourceText06.gen_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.gen_filterMap

/-- info: 'SvelteStatic.Pkg01SourceText06.find_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.find_gen

/-- info: 'SvelteStatic.Pkg01SourceText06.filter_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.filter_gen

/-- info: 'SvelteStatic.Pkg01SourceText06.r_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_instance

/-- info: 'SvelteStatic.Pkg01SourceText06.r_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_module

/-- info: 'SvelteStatic.Pkg01SourceText06.r_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_inst

/-- info: 'SvelteStatic.Pkg01SourceText06.r_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_mod

/-- info: 'SvelteStatic.Pkg01SourceText06.r_moduleFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_moduleFrame

/-- info: 'SvelteStatic.Pkg01SourceText06.r_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_declared

/-- info: 'SvelteStatic.Pkg01SourceText06.r_implicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_implicit

/-- info: 'SvelteStatic.Pkg01SourceText06.r_instanceFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_instanceFrame

/-- info: 'SvelteStatic.Pkg01SourceText06.r_moduleEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_moduleEnv

/-- info: 'SvelteStatic.Pkg01SourceText06.r_scopeEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_scopeEnv

/-- info: 'SvelteStatic.Pkg01SourceText06.r_declaredEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_declaredEnv

/-- info: 'SvelteStatic.Pkg01SourceText06.r_instanceEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_instanceEnv

/-- info: 'SvelteStatic.Pkg01SourceText06.r_rootEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_rootEnv

/-- info: 'SvelteStatic.Pkg01SourceText06.r_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_visits

/-- info: 'SvelteStatic.Pkg01SourceText06.r_frags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_frags

/-- info: 'SvelteStatic.Pkg01SourceText06.r_templateRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_templateRefs

/-- info: 'SvelteStatic.Pkg01SourceText06.r_exportable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_exportable

/-- info: 'SvelteStatic.Pkg01SourceText06.r_snippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_snippets

/-- info: 'SvelteStatic.Pkg01SourceText06.r_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_refs

/-- info: 'SvelteStatic.Pkg01SourceText06.r_classRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_classRefs

/-- info: 'SvelteStatic.Pkg01SourceText06.r_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_rune

/-- info: 'SvelteStatic.Pkg01SourceText06.r_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_candidate

/-- info: 'SvelteStatic.Pkg01SourceText06.r_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_free

/-- info: 'SvelteStatic.Pkg01SourceText06.r_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_await

/-- info: 'SvelteStatic.Pkg01SourceText06.r_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_effective

/-- info: 'SvelteStatic.Pkg01SourceText06.r_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_mode

/-- info: 'SvelteStatic.Pkg01SourceText06.r_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_store

/-- info: 'SvelteStatic.Pkg01SourceText06.r_storeSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_storeSub

/-- info: 'SvelteStatic.Pkg01SourceText06.r_isRune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_isRune

/-- info: 'SvelteStatic.Pkg01SourceText06.r_mkCtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.r_mkCtx

/-- info: 'SvelteStatic.Pkg01SourceText06.c_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_inst

/-- info: 'SvelteStatic.Pkg01SourceText06.c_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_mod

/-- info: 'SvelteStatic.Pkg01SourceText06.c_memberRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_memberRoot

/-- info: 'SvelteStatic.Pkg01SourceText06.c_bindTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_bindTarget

/-- info: 'SvelteStatic.Pkg01SourceText06.c_reassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_reassigned

/-- info: 'SvelteStatic.Pkg01SourceText06.c_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_assignCode

/-- info: 'SvelteStatic.Pkg01SourceText06.t1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t1

/-- info: 'SvelteStatic.Pkg01SourceText06.t2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t2

/-- info: 'SvelteStatic.Pkg01SourceText06.t3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t3

/-- info: 'SvelteStatic.Pkg01SourceText06.t4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t4

/-- info: 'SvelteStatic.Pkg01SourceText06.c_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_storeDiags

/-- info: 'SvelteStatic.Pkg01SourceText06.c_storeNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_storeNames

/-- info: 'SvelteStatic.Pkg01SourceText06.t5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t5

/-- info: 'SvelteStatic.Pkg01SourceText06.t6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t6

/-- info: 'SvelteStatic.Pkg01SourceText06.t7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t7

/-- info: 'SvelteStatic.Pkg01SourceText06.c_unmarked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_unmarked

/-- info: 'SvelteStatic.Pkg01SourceText06.t8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t8

/-- info: 'SvelteStatic.Pkg01SourceText06.t9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t9

/-- info: 'SvelteStatic.Pkg01SourceText06.t10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t10

/-- info: 'SvelteStatic.Pkg01SourceText06.c_runeWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_runeWalk

/-- info: 'SvelteStatic.Pkg01SourceText06.t11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t11

/-- info: 'SvelteStatic.Pkg01SourceText06.t12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t12

/-- info: 'SvelteStatic.Pkg01SourceText06.t13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t13

/-- info: 'SvelteStatic.Pkg01SourceText06.t14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t14

/-- info: 'SvelteStatic.Pkg01SourceText06.t15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t15

/-- info: 'SvelteStatic.Pkg01SourceText06.t16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t16

/-- info: 'SvelteStatic.Pkg01SourceText06.t17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t17

/-- info: 'SvelteStatic.Pkg01SourceText06.t19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t19

/-- info: 'SvelteStatic.Pkg01SourceText06.later_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.later_nil

/-- info: 'SvelteStatic.Pkg01SourceText06.distinct_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.distinct_nil

/-- info: 'SvelteStatic.Pkg01SourceText06.t18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.t18

/-- info: 'SvelteStatic.Pkg01SourceText06.c_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_base

/-- info: 'SvelteStatic.Pkg01SourceText06.c_ignores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_ignores

/-- info: 'SvelteStatic.Pkg01SourceText06.c_withRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_withRef

/-- info: 'SvelteStatic.Pkg01SourceText06.c_classNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_classNames

/-- info: 'SvelteStatic.Pkg01SourceText06.c_suppressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_suppressed

/-- info: 'SvelteStatic.Pkg01SourceText06.c_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_check

/-- info: 'SvelteStatic.Pkg01SourceText06.x3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.x3

/-- info: 'SvelteStatic.Pkg01SourceText06.x4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.x4

/-- info: 'SvelteStatic.Pkg01SourceText06.x_parens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.x_parens

/-- info: 'SvelteStatic.Pkg01SourceText06.x8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.x8

/-- info: 'SvelteStatic.Pkg01SourceText06.x9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.x9

/-- info: 'SvelteStatic.Pkg01SourceText06.x11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.x11

/-- info: 'SvelteStatic.Pkg01SourceText06.x13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.x13

/-- info: 'SvelteStatic.Pkg01SourceText06.x14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.x14

/-- info: 'SvelteStatic.Pkg01SourceText06.x_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.x_rules

/-- info: 'SvelteStatic.Pkg01SourceText06.c_checkAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_checkAll

/-- info: 'SvelteStatic.Pkg01SourceText06.c_componentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_componentDiags

/-- info: 'SvelteStatic.Pkg01SourceText06.c_creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_creation

/-- info: 'SvelteStatic.Pkg01SourceText06.c_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_full

/-- info: 'SvelteStatic.Pkg01SourceText06.c_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_late

/-- info: 'SvelteStatic.Pkg01SourceText06.c_scriptB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_scriptB

/-- info: 'SvelteStatic.Pkg01SourceText06.c_nodeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_nodeB

/-- info: 'SvelteStatic.Pkg01SourceText06.c_textB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.c_textB

/-- info: 'SvelteStatic.Pkg01SourceText06.checkIgnores_retag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.checkIgnores_retag

/-- info: 'SvelteStatic.Pkg01SourceText06.script_generics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.script_generics

/-- info: 'SvelteStatic.Pkg01SourceText06.style_attributes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.style_attributes

/-- info: 'SvelteStatic.Pkg01SourceText06.style_not_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.style_not_component

/-- info: 'SvelteStatic.Pkg01SourceText06.nested_style_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.nested_style_element

/-- info: 'SvelteStatic.Pkg01SourceText06.styles_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.styles_items

/-- info: 'SvelteStatic.Pkg01SourceText06.items_node' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.items_node

/-- info: 'SvelteStatic.Pkg01SourceText06.items_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.items_apart

/-- info: 'SvelteStatic.Pkg01SourceText06.styles_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.styles_outside

/-- info: 'SvelteStatic.Pkg01SourceText06.nested_style_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.nested_style_accepted

/-- info: 'SvelteStatic.Pkg01SourceText06.case_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.case_style

/-- info: 'SvelteStatic.Pkg01SourceText06.listed_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.listed_style

/-- info: 'SvelteStatic.Pkg01SourceText06.startAt_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.startAt_unique

/-- info: 'SvelteStatic.Pkg01SourceText06.no_style_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.no_style_end

/-- info: 'SvelteStatic.Pkg01SourceText06.nested_style_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText06.nested_style_kept
