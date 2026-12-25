/-
  Annex D.3 (SvelteStatic): axiom audit of the package 03-scoping-02, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  the modules `Pkg03Scoping02*.lean` is listed here, in the order of the modules
  (Tree, Clean, Duplicate, Shadow, Names, Class, Encl, Es, Module, Command, Examples).
-/
import SvelteStatic.Pkg03Scoping02Examples

/-- info: 'SvelteStatic.Pkg03Scoping02.Below.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Below.trans

/-- info: 'SvelteStatic.Pkg03Scoping02.Below.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Below.child

/-- info: 'SvelteStatic.Pkg03Scoping02.Below.snoc_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Below.snoc_ind

/-- info: 'SvelteStatic.Pkg03Scoping02.inTemplate_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.inTemplate_root

/-- info: 'SvelteStatic.Pkg03Scoping02.InTemplate.opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.InTemplate.opens

/-- info: 'SvelteStatic.Pkg03Scoping02.Below.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Below.suffix

/-- info: 'SvelteStatic.Pkg03Scoping02.below_of_fromNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.below_of_fromNodes

/-- info: 'SvelteStatic.Pkg03Scoping02.below_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.below_cons

/-- info: 'SvelteStatic.Pkg03Scoping02.fromNodes_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.fromNodes_of_visit

/-- info: 'SvelteStatic.Pkg03Scoping02.opens_visited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.opens_visited

/-- info: 'SvelteStatic.Pkg03Scoping02.visit_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.visit_opens

/-- info: 'SvelteStatic.Pkg03Scoping02.visit_of_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.visit_of_below

/-- info: 'SvelteStatic.Pkg03Scoping02.fragVisits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.fragVisits_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_identBindings' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_identBindings

/-- info: 'SvelteStatic.Pkg03Scoping02.declares_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.declares_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_fragDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_fragDecls

/-- info: 'SvelteStatic.Pkg03Scoping02.each_scope_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.each_scope_contents

/-- info: 'SvelteStatic.Pkg03Scoping02.snippet_scope_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.snippet_scope_contents

/-- info: 'SvelteStatic.Pkg03Scoping02.await_scope_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.await_scope_contents

/-- info: 'SvelteStatic.Pkg03Scoping02.plain_scope_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.plain_scope_contents

/-- info: 'SvelteStatic.Pkg03Scoping02.opens_declares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.opens_declares

/-- info: 'SvelteStatic.Pkg03Scoping02.inTemplate_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.inTemplate_own

/-- info: 'SvelteStatic.Pkg03Scoping02.tag_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.tag_opens

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_valueExprs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_valueExprs

/-- info: 'SvelteStatic.Pkg03Scoping02.attrFrags_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.attrFrags_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.nodeFrags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.nodeFrags_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.component_of_beq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.component_of_beq

/-- info: 'SvelteStatic.Pkg03Scoping02.nameRefs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.nameRefs_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.refAt_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.refAt_scope

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_refOccs_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_refOccs_template

/-- info: 'SvelteStatic.Pkg03Scoping02.template_references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.template_references

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_nil

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_cons

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_append

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_flatMap

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_map

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_filterMap

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_warn

/-- info: 'SvelteStatic.Pkg03Scoping02.cleanO_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.cleanO_none

/-- info: 'SvelteStatic.Pkg03Scoping02.cleanO_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.cleanO_some

/-- info: 'SvelteStatic.Pkg03Scoping02.cleanO_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.cleanO_map

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_toList_map

/-- info: 'SvelteStatic.Pkg03Scoping02.cleanC_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.cleanC_none

/-- info: 'SvelteStatic.Pkg03Scoping02.cleanC_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.cleanC_some

/-- info: 'SvelteStatic.Pkg03Scoping02.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.cleanO_bind

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_checkMode

/-- info: 'SvelteStatic.Pkg03Scoping02.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_checkBinds

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_checkAwait

/-- info: 'SvelteStatic.Pkg03Scoping02.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_callDiags

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_walk

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_checkRunes

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_checkProps

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_checkAttributeDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_dups

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_elementDiags

/-- info: 'SvelteStatic.Pkg03Scoping02.clean_fragmentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.clean_fragmentDiags

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_base_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.severity_of_watched

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_classNameDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_classNameDiags_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_check_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.declares_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.declares_template

/-- info: 'SvelteStatic.Pkg03Scoping02.letBindings_template' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.letBindings_template

/-- info: 'SvelteStatic.Pkg03Scoping02.opens_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.opens_template

/-- info: 'SvelteStatic.Pkg03Scoping02.inTemplate_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.inTemplate_template

/-- info: 'SvelteStatic.Pkg03Scoping02.frameDuplicates_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.frameDuplicates_go

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_frameDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_frameDuplicates

/-- info: 'SvelteStatic.Pkg03Scoping02.template_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.template_part

/-- info: 'SvelteStatic.Pkg03Scoping02.import_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.import_part

/-- info: 'SvelteStatic.Pkg03Scoping02.namespace_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.namespace_part

/-- info: 'SvelteStatic.Pkg03Scoping02.conflict_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.conflict_part

/-- info: 'SvelteStatic.Pkg03Scoping02.declForm_ne' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.declForm_ne

/-- info: 'SvelteStatic.Pkg03Scoping02.split_filter' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.split_filter

/-- info: 'SvelteStatic.Pkg03Scoping02.body_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.body_part

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_checkDuplicates

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg03Scoping02.code_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.code_checkDollarNames

/-- info: 'SvelteStatic.Pkg03Scoping02.code_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.code_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg03Scoping02.code_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.code_checkArguments

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_firstOf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_firstOf

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_firstGlobal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_firstGlobal

/-- info: 'SvelteStatic.Pkg03Scoping02.storeDiags_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.storeDiags_eq

/-- info: 'SvelteStatic.Pkg03Scoping02.storeScoped_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.storeScoped_clean

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_checkStores

/-- info: 'SvelteStatic.Pkg03Scoping02.code_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.code_checkStores

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_check_groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_check_groups

/-- info: 'SvelteStatic.Pkg03Scoping02.duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.duplicate_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.duplicate_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.duplicate_reported

/-- info: 'SvelteStatic.Pkg03Scoping02.module_import_conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.module_import_conflict_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.nodup_flatMap_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.nodup_flatMap_inj

/-- info: 'SvelteStatic.Pkg03Scoping02.nodup_flatMap_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.nodup_flatMap_part

/-- info: 'SvelteStatic.Pkg03Scoping02.split_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.split_unique

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_template_spans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_template_spans

/-- info: 'SvelteStatic.Pkg03Scoping02.template_span_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.template_span_mem

/-- info: 'SvelteStatic.Pkg03Scoping02.item_span_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.item_span_mem

/-- info: 'SvelteStatic.Pkg03Scoping02.body_span_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.body_span_mem

/-- info: 'SvelteStatic.Pkg03Scoping02.template_duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.template_duplicate_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.two_bindings_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.two_bindings_reported

/-- info: 'SvelteStatic.Pkg03Scoping02.repeated_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.repeated_append

/-- info: 'SvelteStatic.Pkg03Scoping02.repeated_idents' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.repeated_idents

/-- info: 'SvelteStatic.Pkg03Scoping02.rows_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.rows_reported

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_implicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_implicit

/-- info: 'SvelteStatic.Pkg03Scoping02.instance_scope_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.instance_scope_contents

/-- info: 'SvelteStatic.Pkg03Scoping02.instance_scope_no_import' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.instance_scope_no_import

/-- info: 'SvelteStatic.Pkg03Scoping02.top_level_namespace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.top_level_namespace_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.instance_not_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.instance_not_duplicate

/-- info: 'SvelteStatic.Pkg03Scoping02.import_duplicate_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.import_duplicate_reported

/-- info: 'SvelteStatic.Pkg03Scoping02.lookup_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.lookup_of_mem

/-- info: 'SvelteStatic.Pkg03Scoping02.instance_shadows_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.instance_shadows_module

/-- info: 'SvelteStatic.Pkg03Scoping02.classRef_dollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.classRef_dollar

/-- info: 'SvelteStatic.Pkg03Scoping02.arguments_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.arguments_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.exempt_beq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.exempt_beq

/-- info: 'SvelteStatic.Pkg03Scoping02.checkDeclaredName_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.checkDeclaredName_binding

/-- info: 'SvelteStatic.Pkg03Scoping02.checkDeclaredName_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.checkDeclaredName_prefix

/-- info: 'SvelteStatic.Pkg03Scoping02.mode_beq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mode_beq

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_checkDollarNames

/-- info: 'SvelteStatic.Pkg03Scoping02.code_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.code_checkDuplicates

/-- info: 'SvelteStatic.Pkg03Scoping02.dollar_groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.dollar_groups

/-- info: 'SvelteStatic.Pkg03Scoping02.dollar_binding_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.dollar_binding_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.dollar_prefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.dollar_prefix_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.dollar_name_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.dollar_name_rejected

/-- info: 'SvelteStatic.Pkg03Scoping02.name_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.name_accepted

/-- info: 'SvelteStatic.Pkg03Scoping02.exempt_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.exempt_accepted

/-- info: 'SvelteStatic.Pkg03Scoping02.legacy_function_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.legacy_function_accepted

/-- info: 'SvelteStatic.Pkg03Scoping02.template_names_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.template_names_accepted

/-- info: 'SvelteStatic.Pkg03Scoping02.global_reference_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.global_reference_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.global_reference_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.global_reference_reported

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_classRefOccs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_classRefOccs_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.withRef_mode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.withRef_mode_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.classNameDiags_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.classNameDiags_errors

/-- info: 'SvelteStatic.Pkg03Scoping02.class_expression_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.class_expression_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.class_expression_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.class_expression_reported

/-- info: 'SvelteStatic.Pkg03Scoping02.class_expression_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.class_expression_rejected

/-- info: 'SvelteStatic.Pkg03Scoping02.class_global_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.class_global_name

/-- info: 'SvelteStatic.Pkg03Scoping02.class_rune_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.class_rune_name

/-- info: 'SvelteStatic.Pkg03Scoping02.class_otherwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.class_otherwise

/-- info: 'SvelteStatic.Pkg03Scoping02.encl_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.encl_nil

/-- info: 'SvelteStatic.Pkg03Scoping02.encl_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.encl_append

/-- info: 'SvelteStatic.Pkg03Scoping02.encl_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.encl_here

/-- info: 'SvelteStatic.Pkg03Scoping02.encl_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.encl_single

/-- info: 'SvelteStatic.Pkg03Scoping02.encl_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.encl_up

/-- info: 'SvelteStatic.Pkg03Scoping02.encl_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.encl_lift

/-- info: 'SvelteStatic.Pkg03Scoping02.encl_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.encl_lifts

/-- info: 'SvelteStatic.Pkg03Scoping02.encl_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.encl_fn

/-- info: 'SvelteStatic.Pkg03Scoping02.encl_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.encl_await

/-- info: 'SvelteStatic.Pkg03Scoping02.walk_encl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.walk_encl

/-- info: 'SvelteStatic.Pkg03Scoping02.walkList_encl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.walkList_encl

/-- info: 'SvelteStatic.Pkg03Scoping02.walkDecls_encl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.walkDecls_encl

/-- info: 'SvelteStatic.Pkg03Scoping02.all_arrows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.all_arrows_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.functionDepth_sorts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.functionDepth_sorts

/-- info: 'SvelteStatic.Pkg03Scoping02.dropWhile_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.dropWhile_split

/-- info: 'SvelteStatic.Pkg03Scoping02.declaringChain_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.declaringChain_split

/-- info: 'SvelteStatic.Pkg03Scoping02.functionDepthOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.functionDepthOf_eq

/-- info: 'SvelteStatic.Pkg03Scoping02.checkEs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.checkEs_eq

/-- info: 'SvelteStatic.Pkg03Scoping02.analysed_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.analysed_group

/-- info: 'SvelteStatic.Pkg03Scoping02.group_of_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.group_of_some

/-- info: 'SvelteStatic.Pkg03Scoping02.fragment?_derive_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.fragment?_derive_none

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_declarations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_declarations

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_references

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_refs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_refs

/-- info: 'SvelteStatic.Pkg03Scoping02.es_arguments_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_arguments_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.opens_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.opens_kind

/-- info: 'SvelteStatic.Pkg03Scoping02.inTemplate_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.inTemplate_depth

/-- info: 'SvelteStatic.Pkg03Scoping02.placeSorts_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.placeSorts_depth

/-- info: 'SvelteStatic.Pkg03Scoping02.functionDepth_le_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.functionDepth_le_one_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.es_checked_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_checked_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.es_declared_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_declared_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.es_dollar_binding_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_dollar_binding_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.es_dollar_prefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_dollar_prefix_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.es_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_rejected

/-- info: 'SvelteStatic.Pkg03Scoping02.es_depth_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_depth_rejected

/-- info: 'SvelteStatic.Pkg03Scoping02.es_runes_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_runes_rejected

/-- info: 'SvelteStatic.Pkg03Scoping02.decl_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.decl_unique

/-- info: 'SvelteStatic.Pkg03Scoping02.es_exempt_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_exempt_accepted

/-- info: 'SvelteStatic.Pkg03Scoping02.es_legacy_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_legacy_accepted

/-- info: 'SvelteStatic.Pkg03Scoping02.es_body_duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_body_duplicate_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.es_two_functions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_two_functions

/-- info: 'SvelteStatic.Pkg03Scoping02.es_params_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_params_body

/-- info: 'SvelteStatic.Pkg03Scoping02.checkModuleU_ofE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.checkModuleU_ofE

/-- info: 'SvelteStatic.Pkg03Scoping02.checkModuleU_ofBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.checkModuleU_ofBase

/-- info: 'SvelteStatic.Pkg03Scoping02.module_arguments_tree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.module_arguments_tree_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.not_importDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.not_importDiags

/-- info: 'SvelteStatic.Pkg03Scoping02.topDeclared_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.topDeclared_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.nameError_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.nameError_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.not_classRules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.not_classRules

/-- info: 'SvelteStatic.Pkg03Scoping02.not_perfDiags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.not_perfDiags

/-- info: 'SvelteStatic.Pkg03Scoping02.not_referencedLocally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.not_referencedLocally

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_moduleDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_moduleDiags_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.checkDeclaredName_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.checkDeclaredName_eq

/-- info: 'SvelteStatic.Pkg03Scoping02.checkDeclaredName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.checkDeclaredName_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.module_dollar_binding_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.module_dollar_binding_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.module_dollar_prefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.module_dollar_prefix_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.module_exempt_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.module_exempt_accepted

/-- info: 'SvelteStatic.Pkg03Scoping02.module_reference_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.module_reference_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.module_global_reference_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.module_global_reference_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.modRuneDiags_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.modRuneDiags_bare

/-- info: 'SvelteStatic.Pkg03Scoping02.module_class_rune_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.module_class_rune_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.module_bare_rune_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.module_bare_rune_reference

/-- info: 'SvelteStatic.Pkg03Scoping02.module_duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.module_duplicate_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.covering_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.covering_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.classApart_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.classApart_sound

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.comp_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.comp_covering

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.comp_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.comp_inside

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.comp_trees' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.comp_trees

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.comp_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.comp_distinct

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.comp_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.comp_names

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.comp_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.comp_class

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.no_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.no_duplicate

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.decl₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.decl₂

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.depths_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.depths_covering

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.depths_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.depths_inside

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.depths_trees' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.depths_trees

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.depths_analysed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.depths_analysed

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.depths_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.depths_frag

/-! Module ClassEs and the examples of its theorems -/

/-- info: 'SvelteStatic.Pkg03Scoping02.walk_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.walk_cls

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_fragClassNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_fragClassNames

/-- info: 'SvelteStatic.Pkg03Scoping02.mem_classNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.mem_classNames

/-- info: 'SvelteStatic.Pkg03Scoping02.es_classRefOccs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_classRefOccs_iff

/-- info: 'SvelteStatic.Pkg03Scoping02.find?_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.find?_unique

/-- info: 'SvelteStatic.Pkg03Scoping02.es_class_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_class_site

/-- info: 'SvelteStatic.Pkg03Scoping02.class_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.class_scoped

/-- info: 'SvelteStatic.Pkg03Scoping02.es_class_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_class_scoped

/-- info: 'SvelteStatic.Pkg03Scoping02.es_class_rune_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.es_class_rune_name

/-- info: 'SvelteStatic.Pkg03Scoping02.module_scope_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.module_scope_contents

/-- info: 'SvelteStatic.Pkg03Scoping02.type_import_not_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.type_import_not_declared

/-- info: 'SvelteStatic.Pkg03Scoping02.resolve_none_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.resolve_none_of

/-- info: 'SvelteStatic.Pkg03Scoping02.type_import_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.type_import_reference

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.scoped_spans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.scoped_spans

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.scoped_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.scoped_covered

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.scoped_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.scoped_local

/-- info: 'SvelteStatic.Pkg03Scoping02.Examples.scoped_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping02.Examples.scoped_store

/-- info: 'SvelteStatic.Pkg03Scoping02.content_scope_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping02.content_scope_contents

/-- info: 'SvelteStatic.Pkg03Scoping02.contentFrame_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping02.contentFrame_kind

/-- info: 'SvelteStatic.Pkg03Scoping02.declares_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping02.declares_scope

/-- info: 'SvelteStatic.Pkg03Scoping02.letBindings_scope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping02.letBindings_scope

/-- info: 'SvelteStatic.Pkg03Scoping02.opens_scopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping02.opens_scopes

/-- info: 'SvelteStatic.Pkg03Scoping02.TwoScopes.before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping02.TwoScopes.before

/-- info: 'SvelteStatic.Pkg03Scoping02.HeadOf.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping02.HeadOf.lookup
