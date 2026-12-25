/-
  Annex D.3 (SvelteStatic): axiom audit of the package 03-scoping-01, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  the modules `Pkg03Scoping01*.lean` is listed here, in the order of the modules
  (Tree, Dup, Clean, Visible, Blocks, Scripts, Declared, ClassWalk, Place, Class, Denote, Command,
  Examples).
-/
import SvelteStatic.Pkg03Scoping01Examples

/-- info: 'SvelteStatic.Pkg03Scoping01.Below.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Below.trans

/-- info: 'SvelteStatic.Pkg03Scoping01.Below.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Below.child

/-- info: 'SvelteStatic.Pkg03Scoping01.Below.snoc_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Below.snoc_ind

/-- info: 'SvelteStatic.Pkg03Scoping01.inTemplate_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.inTemplate_root

/-- info: 'SvelteStatic.Pkg03Scoping01.InTemplate.opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.InTemplate.opens

/-- info: 'SvelteStatic.Pkg03Scoping01.Below.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Below.suffix

/-- info: 'SvelteStatic.Pkg03Scoping01.below_of_fromNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.below_of_fromNodes

/-- info: 'SvelteStatic.Pkg03Scoping01.below_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.below_cons

/-- info: 'SvelteStatic.Pkg03Scoping01.fromNodes_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.fromNodes_of_visit

/-- info: 'SvelteStatic.Pkg03Scoping01.opens_visited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.opens_visited

/-- info: 'SvelteStatic.Pkg03Scoping01.visit_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.visit_opens

/-- info: 'SvelteStatic.Pkg03Scoping01.visit_of_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.visit_of_below

/-- info: 'SvelteStatic.Pkg03Scoping01.fragVisits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.fragVisits_iff

/-- info: 'SvelteStatic.Pkg03Scoping01.mem_identBindings' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.mem_identBindings

/-- info: 'SvelteStatic.Pkg03Scoping01.declares_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.declares_iff

/-- info: 'SvelteStatic.Pkg03Scoping01.mem_fragDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.mem_fragDecls

/-- info: 'SvelteStatic.Pkg03Scoping01.each_scope_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.each_scope_contents

/-- info: 'SvelteStatic.Pkg03Scoping01.snippet_scope_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.snippet_scope_contents

/-- info: 'SvelteStatic.Pkg03Scoping01.await_scope_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.await_scope_contents

/-- info: 'SvelteStatic.Pkg03Scoping01.plain_scope_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.plain_scope_contents

/-- info: 'SvelteStatic.Pkg03Scoping01.opens_declares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.opens_declares

/-- info: 'SvelteStatic.Pkg03Scoping01.inTemplate_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.inTemplate_own

/-- info: 'SvelteStatic.Pkg03Scoping01.tag_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.tag_opens

/-- info: 'SvelteStatic.Pkg03Scoping01.mem_valueExprs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.mem_valueExprs

/-- info: 'SvelteStatic.Pkg03Scoping01.attrFrags_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.attrFrags_iff

/-- info: 'SvelteStatic.Pkg03Scoping01.nodeFrags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.nodeFrags_iff

/-- info: 'SvelteStatic.Pkg03Scoping01.component_of_beq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.component_of_beq

/-- info: 'SvelteStatic.Pkg03Scoping01.nameRefs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.nameRefs_iff

/-- info: 'SvelteStatic.Pkg03Scoping01.refAt_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.refAt_scope

/-- info: 'SvelteStatic.Pkg03Scoping01.mem_refOccs_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.mem_refOccs_template

/-- info: 'SvelteStatic.Pkg03Scoping01.template_references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.template_references

/-- info: 'SvelteStatic.Pkg03Scoping01.check_of_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.check_of_checkDuplicates

/-- info: 'SvelteStatic.Pkg03Scoping01.check_of_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.check_of_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg03Scoping01.frameDuplicates_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.frameDuplicates_go

/-- info: 'SvelteStatic.Pkg03Scoping01.mem_frameDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.mem_frameDuplicates

/-- info: 'SvelteStatic.Pkg03Scoping01.declares_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.declares_template

/-- info: 'SvelteStatic.Pkg03Scoping01.letBindings_template' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.letBindings_template

/-- info: 'SvelteStatic.Pkg03Scoping01.opens_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.opens_template

/-- info: 'SvelteStatic.Pkg03Scoping01.inTemplate_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.inTemplate_template

/-- info: 'SvelteStatic.Pkg03Scoping01.check_scope_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.check_scope_duplicate

/-- info: 'SvelteStatic.Pkg03Scoping01.lookup_or_earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.lookup_or_earlier

/-- info: 'SvelteStatic.Pkg03Scoping01.accepted_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.accepted_lookup

/-- info: 'SvelteStatic.Pkg03Scoping01.accepted_namespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.accepted_namespace

/-- info: 'SvelteStatic.Pkg03Scoping01.accepted_import' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.accepted_import

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_nil

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_cons

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_append

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_flatMap

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_map

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_filterMap

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_warn

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.cleanO_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.cleanO_none

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.cleanO_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.cleanO_some

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.cleanO_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.cleanO_map

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_toList_map

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.cleanC_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.cleanC_none

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.cleanC_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.cleanC_some

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.cleanO_bind

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkArguments

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_storeDiags

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkStores

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkMode

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkBinds

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkAwait

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_callDiags

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_walk

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkRunes

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkProps

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkAttributeDuplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_dups

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_elementDiags

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.clean_fragmentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.clean_fragmentDiags

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.mem_base_iff

/-- info: 'SvelteStatic.Pkg03Scoping01.Clean.checkDollarSnippets_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Clean.checkDollarSnippets_only

/-- info: 'SvelteStatic.Pkg03Scoping01.reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.reported

/-- info: 'SvelteStatic.Pkg03Scoping01.own_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.own_unique

/-- info: 'SvelteStatic.Pkg03Scoping01.script_scopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.script_scopes

/-- info: 'SvelteStatic.Pkg03Scoping01.enclosing_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.enclosing_scope

/-- info: 'SvelteStatic.Pkg03Scoping01.mem_of_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.mem_of_lookup

/-- info: 'SvelteStatic.Pkg03Scoping01.refAt_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.refAt_suffix

/-- info: 'SvelteStatic.Pkg03Scoping01.fragment_scopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.fragment_scopes

/-- info: 'SvelteStatic.Pkg03Scoping01.shadows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.shadows

/-- info: 'SvelteStatic.Pkg03Scoping01.fragment_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.fragment_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.fragment_not_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.fragment_not_outside

/-- info: 'SvelteStatic.Pkg03Scoping01.sibling_not_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.sibling_not_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.outer_not_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.outer_not_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.each_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.each_parts

/-- info: 'SvelteStatic.Pkg03Scoping01.each_references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.each_references

/-- info: 'SvelteStatic.Pkg03Scoping01.each_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.each_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.each_not_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.each_not_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.await_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.await_parts

/-- info: 'SvelteStatic.Pkg03Scoping01.await_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.await_branch

/-- info: 'SvelteStatic.Pkg03Scoping01.await_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.await_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.await_frames_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.await_frames_ne

/-- info: 'SvelteStatic.Pkg03Scoping01.await_not_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.await_not_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.snippet_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.snippet_parts

/-- info: 'SvelteStatic.Pkg03Scoping01.snippet_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.snippet_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.snippet_name_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.snippet_name_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.snippet_parameter_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.snippet_parameter_duplicate

/-- info: 'SvelteStatic.Pkg03Scoping01.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.mem_check_iff

/-- info: 'SvelteStatic.Pkg03Scoping01.role_of_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.role_of_beq

/-- info: 'SvelteStatic.Pkg03Scoping01.template_duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.template_duplicate_iff

/-- info: 'SvelteStatic.Pkg03Scoping01.snippet_nested_redeclared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.snippet_nested_redeclared

/-- info: 'SvelteStatic.Pkg03Scoping01.script_references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.script_references

/-- info: 'SvelteStatic.Pkg03Scoping01.module_scope_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.module_scope_contents

/-- info: 'SvelteStatic.Pkg03Scoping01.topSnippet_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.topSnippet_lookup

/-- info: 'SvelteStatic.Pkg03Scoping01.topSnippet_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.topSnippet_found

/-- info: 'SvelteStatic.Pkg03Scoping01.rootSnippet_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.rootSnippet_found

/-- info: 'SvelteStatic.Pkg03Scoping01.template_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.template_outer

/-- info: 'SvelteStatic.Pkg03Scoping01.module_binding_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.module_binding_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.module_snippet_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.module_snippet_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.instance_binding_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.instance_binding_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.instance_binding_not_in_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.instance_binding_not_in_module

/-- info: 'SvelteStatic.Pkg03Scoping01.import_hoisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.import_hoisted

/-- info: 'SvelteStatic.Pkg03Scoping01.dollar_snippet_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.dollar_snippet_scope

/-- info: 'SvelteStatic.Pkg03Scoping01.dollar_snippet_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.dollar_snippet_duplicate

/-- info: 'SvelteStatic.Pkg03Scoping01.snippet_shadows_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.snippet_shadows_module

/-- info: 'SvelteStatic.Pkg03Scoping01.shadowing_not_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.shadowing_not_duplicate

/-- info: 'SvelteStatic.Pkg03Scoping01.instance_script_bindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.instance_script_bindings

/-- info: 'SvelteStatic.Pkg03Scoping01.itemDeclares_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.itemDeclares_iff

/-- info: 'SvelteStatic.Pkg03Scoping01.module_scope_declares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.module_scope_declares

/-- info: 'SvelteStatic.Pkg03Scoping01.instance_scope_declares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.instance_scope_declares

/-- info: 'SvelteStatic.Pkg03Scoping01.frame_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.frame_declared

/-- info: 'SvelteStatic.Pkg03Scoping01.module_declaration_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.module_declaration_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.instance_declaration_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.instance_declaration_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.fragment_not_in_scripts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.fragment_not_in_scripts

/-- info: 'SvelteStatic.Pkg03Scoping01.notName_base' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.notName_base

/-- info: 'SvelteStatic.Pkg03Scoping01.same_refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.same_refl

/-- info: 'SvelteStatic.Pkg03Scoping01.same_push' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.same_push

/-- info: 'SvelteStatic.Pkg03Scoping01.same_enter' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.same_enter

/-- info: 'SvelteStatic.Pkg03Scoping01.cl_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.cl_mono

/-- info: 'SvelteStatic.Pkg03Scoping01.cl_lift1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.cl_lift1

/-- info: 'SvelteStatic.Pkg03Scoping01.cl_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.cl_lift

/-- info: 'SvelteStatic.Pkg03Scoping01.cl_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.cl_lifts

/-- info: 'SvelteStatic.Pkg03Scoping01.cl_append_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.cl_append_in

/-- info: 'SvelteStatic.Pkg03Scoping01.cl_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.cl_append

/-- info: 'SvelteStatic.Pkg03Scoping01.cl_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.cl_nil

/-- info: 'SvelteStatic.Pkg03Scoping01.cl_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.cl_here

/-- info: 'SvelteStatic.Pkg03Scoping01.cl_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.cl_single

/-- info: 'SvelteStatic.Pkg03Scoping01.walkList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.walkList_append

/-- info: 'SvelteStatic.Pkg03Scoping01.cl_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.cl_await

/-- info: 'SvelteStatic.Pkg03Scoping01.walk_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.walk_class

/-- info: 'SvelteStatic.Pkg03Scoping01.walkList_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.walkList_class

/-- info: 'SvelteStatic.Pkg03Scoping01.walkDecls_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.walkDecls_class

/-- info: 'SvelteStatic.Pkg03Scoping01.mem_walkList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.mem_walkList

/-- info: 'SvelteStatic.Pkg03Scoping01.calls_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.calls_parts

/-- info: 'SvelteStatic.Pkg03Scoping01.ex_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.ex_cons

/-- info: 'SvelteStatic.Pkg03Scoping01.ex_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.ex_append

/-- info: 'SvelteStatic.Pkg03Scoping01.ex_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.ex_map

/-- info: 'SvelteStatic.Pkg03Scoping01.ex_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.ex_nil

/-- info: 'SvelteStatic.Pkg03Scoping01.mem_walkDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.mem_walkDecls

/-- info: 'SvelteStatic.Pkg03Scoping01.own_absurd' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.own_absurd

/-- info: 'SvelteStatic.Pkg03Scoping01.own_await' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.own_await

/-- info: 'SvelteStatic.Pkg03Scoping01.mem_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.mem_walk

/-- info: 'SvelteStatic.Pkg03Scoping01.uses_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.uses_walk

/-- info: 'SvelteStatic.Pkg03Scoping01.declared_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.declared_walk

/-- info: 'SvelteStatic.Pkg03Scoping01.parts_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.parts_children

/-- info: 'SvelteStatic.Pkg03Scoping01.parts_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.parts_lt

/-- info: 'SvelteStatic.Pkg03Scoping01.parts_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.parts_sub

/-- info: 'SvelteStatic.Pkg03Scoping01.stands_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.stands_sub

/-- info: 'SvelteStatic.Pkg03Scoping01.stands_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.stands_walk

/-- info: 'SvelteStatic.Pkg03Scoping01.walk_stands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.walk_stands

/-- info: 'SvelteStatic.Pkg03Scoping01.walk_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.walk_refs

/-- info: 'SvelteStatic.Pkg03Scoping01.walk_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.walk_decls

/-- info: 'SvelteStatic.Pkg03Scoping01.analyze_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.analyze_refs

/-- info: 'SvelteStatic.Pkg03Scoping01.class_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.class_unique

/-- info: 'SvelteStatic.Pkg03Scoping01.mem_refs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.mem_refs

/-- info: 'SvelteStatic.Pkg03Scoping01.mem_decls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.mem_decls

/-- info: 'SvelteStatic.Pkg03Scoping01.step_chain' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.step_chain

/-- info: 'SvelteStatic.Pkg03Scoping01.reach_chain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.reach_chain

/-- info: 'SvelteStatic.Pkg03Scoping01.inClass_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.inClass_chain

/-- info: 'SvelteStatic.Pkg03Scoping01.root_no_class' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.root_no_class

/-- info: 'SvelteStatic.Pkg03Scoping01.classScope_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.classScope_decl

/-- info: 'SvelteStatic.Pkg03Scoping01.class_name_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.class_name_visible

/-- info: 'SvelteStatic.Pkg03Scoping01.class_name_only_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.class_name_only_inside

/-- info: 'SvelteStatic.Pkg03Scoping01.class_name_denoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.class_name_denoted

/-- info: 'SvelteStatic.Pkg03Scoping01.class_name_not_denoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.class_name_not_denoted

/-- info: 'SvelteStatic.Pkg03Scoping01.fragTargets_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.fragTargets_iff

/-- info: 'SvelteStatic.Pkg03Scoping01.class_walk_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.class_walk_sub

/-- info: 'SvelteStatic.Pkg03Scoping01.class_name_in_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.class_name_in_body

/-- info: 'SvelteStatic.Pkg03Scoping01.class_name_sole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.class_name_sole

/-- info: 'SvelteStatic.Pkg03Scoping01.class_name_nowhere_else' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.class_name_nowhere_else

/-- info: 'SvelteStatic.Pkg03Scoping01.groupFor_analysed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.groupFor_analysed

/-- info: 'SvelteStatic.Pkg03Scoping01.fragTargets_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.fragTargets_complete

/-- info: 'SvelteStatic.Pkg03Scoping01.componentTargets_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.componentTargets_check

/-- info: 'SvelteStatic.Pkg03Scoping01.apart_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.apart_sound

/-- info: 'SvelteStatic.Pkg03Scoping01.covered_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.covered_sound

/-- info: 'SvelteStatic.Pkg03Scoping01.scopes_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.scopes_output

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.accepted_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.accepted_of

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.acc

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.accS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.accS

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.dist

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.distS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.distS

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.apartS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.apartS

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.apartC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.apartC

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.refTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.refTag

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.in_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.in_each

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.in_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.in_await

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.in_snip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.in_snip

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.eachB_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.eachB_mem

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.classes' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.classes

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.occurs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.occurs

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.stands_cls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.stands_cls

/-- info: 'SvelteStatic.Pkg03Scoping01.Examples.uses_static' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping01.Examples.uses_static

/-- info: 'SvelteStatic.Pkg03Scoping01.same_label' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping01.same_label

/-- info: 'SvelteStatic.Pkg03Scoping01.inTemplate_scopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping01.inTemplate_scopes

/-- info: 'SvelteStatic.Pkg03Scoping01.visible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping01.visible_iff

/-- info: 'SvelteStatic.Pkg03Scoping01.content_scope_contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping01.content_scope_contents

/-- info: 'SvelteStatic.Pkg03Scoping01.contentFrame_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping01.contentFrame_kind

/-- info: 'SvelteStatic.Pkg03Scoping01.declares_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping01.declares_scope

/-- info: 'SvelteStatic.Pkg03Scoping01.letBindings_scope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping01.letBindings_scope

/-- info: 'SvelteStatic.Pkg03Scoping01.opens_scopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping01.opens_scopes

/-- info: 'SvelteStatic.Pkg03Scoping01.TwoScopes.before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping01.TwoScopes.before

/-- info: 'SvelteStatic.Pkg03Scoping01.HeadOf.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping01.HeadOf.lookup
