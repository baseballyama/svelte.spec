/-
  Annex D.3 (SvelteStatic): axiom audit of the package 16-special-elements-01, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules `Pkg16SpecialElements01*.lean` is listed here, in file order.
-/

import SvelteStatic.Pkg16SpecialElements01Examples

/-- info: 'SvelteStatic.Pkg16SpecialElements01.elemAt_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.elemAt_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.ElemAt.pos_ne_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.ElemAt.pos_ne_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements01.nestedAt_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.nestedAt_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.ownAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.ownAt_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.ElemAt.unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.ElemAt.unique

/-- info: 'SvelteStatic.Pkg16SpecialElements01.subFragments_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.subFragments_ne_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Rep.nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Rep.nil

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Rep.congr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Rep.congr

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Rep.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Rep.append

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Rep.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Rep.map

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Rep.mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Rep.mem

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Rep.filter' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Rep.filter

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Rep.two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Rep.two

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Rep.of_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Rep.of_drop

/-- info: 'SvelteStatic.Pkg16SpecialElements01.elemsOf_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.elemsOf_append

/-- info: 'SvelteStatic.Pkg16SpecialElements01.elemsOf_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.elemsOf_cons

/-- info: 'SvelteStatic.Pkg16SpecialElements01.mem_ownElems' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.mem_ownElems

/-- info: 'SvelteStatic.Pkg16SpecialElements01.mem_elemsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.mem_elemsOf

/-- info: 'SvelteStatic.Pkg16SpecialElements01.RepV.congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.RepV.congr

/-- info: 'SvelteStatic.Pkg16SpecialElements01.repV_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.repV_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements01.rep_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.rep_own

/-- info: 'SvelteStatic.Pkg16SpecialElements01.repV_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.repV_single

/-- info: 'SvelteStatic.Pkg16SpecialElements01.repV_sub_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.repV_sub_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements01.repV_sub_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.repV_sub_append

/-- info: 'SvelteStatic.Pkg16SpecialElements01.repV_nested_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.repV_nested_cons

/-- info: 'SvelteStatic.Pkg16SpecialElements01.repV_visitNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.repV_visitNodes

/-- info: 'SvelteStatic.Pkg16SpecialElements01.rep_fragVisits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.rep_fragVisits

/-- info: 'SvelteStatic.Pkg16SpecialElements01.nested_iff_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.nested_iff_visit

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_cons

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_append

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_flatMap

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_map

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_filterMap

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_warn

/-- info: 'SvelteStatic.Pkg16SpecialElements01.cleanO_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.cleanO_none

/-- info: 'SvelteStatic.Pkg16SpecialElements01.cleanO_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.cleanO_some

/-- info: 'SvelteStatic.Pkg16SpecialElements01.cleanO_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.cleanO_map

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_toList_map

/-- info: 'SvelteStatic.Pkg16SpecialElements01.cleanC_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.cleanC_none

/-- info: 'SvelteStatic.Pkg16SpecialElements01.cleanC_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.cleanC_some

/-- info: 'SvelteStatic.Pkg16SpecialElements01.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.cleanO_bind

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg16SpecialElements01.cleanC_checkDeclaredName' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkArguments

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_storeDiags

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkStores

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkDollarSnippets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkImportsExports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkMode

/-- info: 'SvelteStatic.Pkg16SpecialElements01.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkBinds

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkAwait

/-- info: 'SvelteStatic.Pkg16SpecialElements01.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_callDiags

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_walk

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkRunes

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkProps

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkScriptWarnings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkAttributeDuplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_checkOptionsElement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_dups

/-- info: 'SvelteStatic.Pkg16SpecialElements01.clean_legacyElementDiags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Childless.rootOnly' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Childless.rootOnly

/-- info: 'SvelteStatic.Pkg16SpecialElements01.nested_inside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.nested_inside

/-- info: 'SvelteStatic.Pkg16SpecialElements01.mem_ite' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.mem_ite

/-- info: 'SvelteStatic.Pkg16SpecialElements01.mem_ite'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.mem_ite'

/-- info: 'SvelteStatic.Pkg16SpecialElements01.kind_beq_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.kind_beq_root

/-- info: 'SvelteStatic.Pkg16SpecialElements01.mem_elementDiags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.mem_elementDiags_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.form_beq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.form_beq

/-- info: 'SvelteStatic.Pkg16SpecialElements01.mem_componentWide_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.mem_componentWide_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.mem_base_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.severity_of_watched

/-- info: 'SvelteStatic.Pkg16SpecialElements01.mem_checkClassNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.mem_checkClassNames

/-- info: 'SvelteStatic.Pkg16SpecialElements01.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.mem_check_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.rep_ofKind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.rep_ofKind

/-- info: 'SvelteStatic.Pkg16SpecialElements01.rep_allOptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.rep_allOptions

/-- info: 'SvelteStatic.Pkg16SpecialElements01.duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.duplicate

/-- info: 'SvelteStatic.Pkg16SpecialElements01.duplicate_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.duplicate_source

/-- info: 'SvelteStatic.Pkg16SpecialElements01.duplicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.duplicate_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.placement

/-- info: 'SvelteStatic.Pkg16SpecialElements01.placement_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.placement_source

/-- info: 'SvelteStatic.Pkg16SpecialElements01.placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.placement_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.no_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.no_content

/-- info: 'SvelteStatic.Pkg16SpecialElements01.no_content_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.no_content_source

/-- info: 'SvelteStatic.Pkg16SpecialElements01.no_content_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.no_content_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.duplicate_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.duplicate_at_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.placement_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.placement_at_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.no_content_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.no_content_at_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.top_level_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.top_level_ok

/-- info: 'SvelteStatic.Pkg16SpecialElements01.top_level_element_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.top_level_element_ok

/-- info: 'SvelteStatic.Pkg16SpecialElements01.picks_eq_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.picks_eq_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements01.nodes_eq_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.nodes_eq_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements01.mem_picks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.mem_picks

/-- info: 'SvelteStatic.Pkg16SpecialElements01.node_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.node_mem

/-- info: 'SvelteStatic.Pkg16SpecialElements01.pick_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.pick_single

/-- info: 'SvelteStatic.Pkg16SpecialElements01.text_is_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.text_is_node

/-- info: 'SvelteStatic.Pkg16SpecialElements01.comment_is_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.comment_is_node

/-- info: 'SvelteStatic.Pkg16SpecialElements01.ref_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.ref_inv

/-- info: 'SvelteStatic.Pkg16SpecialElements01.seq_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.seq_inv

/-- info: 'SvelteStatic.Pkg16SpecialElements01.lit_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.lit_inv

/-- info: 'SvelteStatic.Pkg16SpecialElements01.lit_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.lit_none

/-- info: 'SvelteStatic.Pkg16SpecialElements01.refChoice_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.refChoice_inv

/-- info: 'SvelteStatic.Pkg16SpecialElements01.fragment_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.fragment_empty_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.tag_rule' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.tag_rule

/-- info: 'SvelteStatic.Pkg16SpecialElements01.special_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.special_rule

/-- info: 'SvelteStatic.Pkg16SpecialElements01.kind_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.kind_rule

/-- info: 'SvelteStatic.Pkg16SpecialElements01.and_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.and_inv

/-- info: 'SvelteStatic.Pkg16SpecialElements01.contentOf_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.contentOf_unique

/-- info: 'SvelteStatic.Pkg16SpecialElements01.tagged_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.tagged_form

/-- info: 'SvelteStatic.Pkg16SpecialElements01.tagged_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.tagged_content

/-- info: 'SvelteStatic.Pkg16SpecialElements01.special_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.special_content

/-- info: 'SvelteStatic.Pkg16SpecialElements01.known_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.known_rule

/-- info: 'SvelteStatic.Pkg16SpecialElements01.known_kind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.known_kind

/-- info: 'SvelteStatic.Pkg16SpecialElements01.refsOf_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.refsOf_none

/-- info: 'SvelteStatic.Pkg16SpecialElements01.refsOf_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.refsOf_first

/-- info: 'SvelteStatic.Pkg16SpecialElements01.special_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.special_refs

/-- info: 'SvelteStatic.Pkg16SpecialElements01.litAt_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.litAt_agree

/-- info: 'SvelteStatic.Pkg16SpecialElements01.namedAt_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.namedAt_unique

/-- info: 'SvelteStatic.Pkg16SpecialElements01.known_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.known_match

/-- info: 'SvelteStatic.Pkg16SpecialElements01.special_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.special_form

/-- info: 'SvelteStatic.Pkg16SpecialElements01.validateList_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.validateList_none_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.validateList_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.validateList_some

/-- info: 'SvelteStatic.Pkg16SpecialElements01.isRootOnlyForm_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.isRootOnlyForm_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.misplaced_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.misplaced_reported

/-- info: 'SvelteStatic.Pkg16SpecialElements01.reported_misplaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.reported_misplaced

/-- info: 'SvelteStatic.Pkg16SpecialElements01.names_of_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.names_of_kind

/-- info: 'SvelteStatic.Pkg16SpecialElements01.names_of_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.names_of_options

/-- info: 'SvelteStatic.Pkg16SpecialElements01.nodup_iff_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.nodup_iff_filter

/-- info: 'SvelteStatic.Pkg16SpecialElements01.drop_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.drop_ne_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements01.nodup_iff_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.nodup_iff_check

/-- info: 'SvelteStatic.Pkg16SpecialElements01.mem_inSourceOrder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.mem_inSourceOrder

/-- info: 'SvelteStatic.Pkg16SpecialElements01.validate_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.validate_none_iff

/-- info: 'SvelteStatic.Pkg16SpecialElements01.validate_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.validate_some

/-- info: 'SvelteStatic.Pkg16SpecialElements01.validate_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.validate_duplicate

/-- info: 'SvelteStatic.Pkg16SpecialElements01.validate_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.validate_placement

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Examples.not_elemAt_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Examples.not_elemAt_nil

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Examples.elemAt_text' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Examples.elemAt_text

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Examples.bad_positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Examples.bad_positions

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Examples.at_w1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Examples.at_w1

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Examples.at_w2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Examples.at_w2

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Examples.bad_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Examples.bad_distinct

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Examples.good_positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Examples.good_positions

/-- info: 'SvelteStatic.Pkg16SpecialElements01.Examples.src_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg16SpecialElements01.Examples.src_matches
