/-
  Annex D.8 (SvelteStyle), work package 17-styling-03: axiom audit (sec-annex-d-lean-checking).
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file
  order.
-/
import SvelteStyle.Pkg17Styling03Source

/-- info: 'SvelteStyle.Pkg17Styling03.isGlobal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.isGlobal_iff

/-- info: 'SvelteStyle.Pkg17Styling03.unscoped_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.unscoped_iff

/-- info: 'SvelteStyle.Pkg17Styling03.parentInfo_isSome' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.parentInfo_isSome

/-- info: 'SvelteStyle.Pkg17Styling03.parentInfo_cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.parentInfo_cons

/-- info: 'SvelteStyle.Pkg17Styling03.RuleIn.tail' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.RuleIn.tail

/-- info: 'SvelteStyle.Pkg17Styling03.mem_itemsErrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_itemsErrs

/-- info: 'SvelteStyle.Pkg17Styling03.argOf_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.argOf_iff

/-- info: 'SvelteStyle.Pkg17Styling03.mem_cxsErrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_cxsErrs

/-- info: 'SvelteStyle.Pkg17Styling03.mem_relsArgErrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_relsArgErrs

/-- info: 'SvelteStyle.Pkg17Styling03.mem_selsArgErrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_selsArgErrs

/-- info: 'SvelteStyle.Pkg17Styling03.find_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.find_split

/-- info: 'SvelteStyle.Pkg17Styling03.split_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.split_unique

/-- info: 'SvelteStyle.Pkg17Styling03.isBare_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.isBare_iff

/-- info: 'SvelteStyle.Pkg17Styling03.starts_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.starts_iff

/-- info: 'SvelteStyle.Pkg17Styling03.lone_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.lone_iff

/-- info: 'SvelteStyle.Pkg17Styling03.loneBlock_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.loneBlock_iff

/-- info: 'SvelteStyle.Pkg17Styling03.mem_globalSimpleErrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_globalSimpleErrs

/-- info: 'SvelteStyle.Pkg17Styling03.mem_cxOwnErrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_cxOwnErrs

/-- info: 'SvelteStyle.Pkg17Styling03.mem_bareGlobalErrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_bareGlobalErrs

/-- info: 'SvelteStyle.Pkg17Styling03.nestAt_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.nestAt_iff

/-- info: 'SvelteStyle.Pkg17Styling03.nestSels_pc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.nestSels_pc

/-- info: 'SvelteStyle.Pkg17Styling03.exists_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.exists_cons

/-- info: 'SvelteStyle.Pkg17Styling03.cxsNest_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.cxsNest_pos

/-- info: 'SvelteStyle.Pkg17Styling03.relsNest_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.relsNest_pos

/-- info: 'SvelteStyle.Pkg17Styling03.selsNest_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.selsNest_pos

/-- info: 'SvelteStyle.Pkg17Styling03.nest_not_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.nest_not_first

/-- info: 'SvelteStyle.Pkg17Styling03.nesting_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.nesting_iff

/-- info: 'SvelteStyle.Pkg17Styling03.mem_ite_singleton' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_ite_singleton

/-- info: 'SvelteStyle.Pkg17Styling03.mem_ruleErrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_ruleErrs

/-- info: 'SvelteStyle.Pkg17Styling03.mem_sheetErrors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_sheetErrors

/-- info: 'SvelteStyle.Pkg17Styling03.isEmpty_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.isEmpty_false

/-- info: 'SvelteStyle.Pkg17Styling03.modifier_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.modifier_start

/-- info: 'SvelteStyle.Pkg17Styling03.bare_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.bare_code

/-- info: 'SvelteStyle.Pkg17Styling03.modifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.modifier

/-- info: 'SvelteStyle.Pkg17Styling03.block_combinator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.block_combinator

/-- info: 'SvelteStyle.Pkg17Styling03.lone_rel' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.lone_rel

/-- info: 'SvelteStyle.Pkg17Styling03.lone_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.lone_declaration

/-- info: 'SvelteStyle.Pkg17Styling03.block_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.block_list

/-- info: 'SvelteStyle.Pkg17Styling03.own_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.own_code

/-- info: 'SvelteStyle.Pkg17Styling03.block_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.block_placement

/-- info: 'SvelteStyle.Pkg17Styling03.global_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.global_placement

/-- info: 'SvelteStyle.Pkg17Styling03.global_selector_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.global_selector_list

/-- info: 'SvelteStyle.Pkg17Styling03.type_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.type_after

/-- info: 'SvelteStyle.Pkg17Styling03.global_selector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.global_selector

/-- info: 'SvelteStyle.Pkg17Styling03.nesting_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.nesting_placement

/-- info: 'SvelteStyle.Pkg17Styling03.leading_combinator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.leading_combinator

/-- info: 'SvelteStyle.Pkg17Styling03.codes_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.codes_complete

/-- info: 'SvelteStyle.Pkg17Styling03.no_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.no_error_iff

/-- info: 'SvelteStyle.Pkg17Styling03.ofSimples_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.ofSimples_map

/-- info: 'SvelteStyle.Pkg17Styling03.ofRelatives_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.ofRelatives_map

/-- info: 'SvelteStyle.Pkg17Styling03.ofComplexes_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.ofComplexes_map

/-- info: 'SvelteStyle.Pkg17Styling03.isBare_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.isBare_of

/-- info: 'SvelteStyle.Pkg17Styling03.isType_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.isType_of

/-- info: 'SvelteStyle.Pkg17Styling03.starts_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.starts_of

/-- info: 'SvelteStyle.Pkg17Styling03.single_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.single_of

/-- info: 'SvelteStyle.Pkg17Styling03.unscoped_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.unscoped_of

/-- info: 'SvelteStyle.Pkg17Styling03.allGlobal_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.allGlobal_of

/-- info: 'SvelteStyle.Pkg17Styling03.relsGlobal_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.relsGlobal_of

/-- info: 'SvelteStyle.Pkg17Styling03.selsGlobal_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.selsGlobal_of

/-- info: 'SvelteStyle.Pkg17Styling03.orPE_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.orPE_of

/-- info: 'SvelteStyle.Pkg17Styling03.global_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.global_of

/-- info: 'SvelteStyle.Pkg17Styling03.texts_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.texts_append

/-- info: 'SvelteStyle.Pkg17Styling03.texts_flatMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.texts_flatMap

/-- info: 'SvelteStyle.Pkg17Styling03.texts_ite' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.texts_ite

/-- info: 'SvelteStyle.Pkg17Styling03.findIdx_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.findIdx_of

/-- info: 'SvelteStyle.Pkg17Styling03.find_zipIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.find_zipIdx

/-- info: 'SvelteStyle.Pkg17Styling03.find_zipIdx_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.find_zipIdx_none

/-- info: 'SvelteStyle.Pkg17Styling03.headType_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.headType_of

/-- info: 'SvelteStyle.Pkg17Styling03.next_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.next_of

/-- info: 'SvelteStyle.Pkg17Styling03.texts_complexDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.texts_complexDiags

/-- info: 'SvelteStyle.Pkg17Styling03.texts_complexes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.texts_complexes

/-- info: 'SvelteStyle.Pkg17Styling03.texts_relatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.texts_relatives

/-- info: 'SvelteStyle.Pkg17Styling03.texts_simples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.texts_simples

/-- info: 'SvelteStyle.Pkg17Styling03.nestOf_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.nestOf_append

/-- info: 'SvelteStyle.Pkg17Styling03.count_complexes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.count_complexes

/-- info: 'SvelteStyle.Pkg17Styling03.count_relatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.count_relatives

/-- info: 'SvelteStyle.Pkg17Styling03.count_simples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.count_simples

/-- info: 'SvelteStyle.Pkg17Styling03.count_nestingSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.count_nestingSpans

/-- info: 'SvelteStyle.Pkg17Styling03.nest_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.nest_nonempty

/-- info: 'SvelteStyle.Pkg17Styling03.exempt_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.exempt_cases

/-- info: 'SvelteStyle.Pkg17Styling03.span_bne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.span_bne

/-- info: 'SvelteStyle.Pkg17Styling03.exists_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.exists_other

/-- info: 'SvelteStyle.Pkg17Styling03.nest_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.nest_filter

/-- info: 'SvelteStyle.Pkg17Styling03.lone_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.lone_of

/-- info: 'SvelteStyle.Pkg17Styling03.loneBlock_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.loneBlock_of

/-- info: 'SvelteStyle.Pkg17Styling03.decl_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.decl_of

/-- info: 'SvelteStyle.Pkg17Styling03.firstBare_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.firstBare_of

/-- info: 'SvelteStyle.Pkg17Styling03.comb_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.comb_of

/-- info: 'SvelteStyle.Pkg17Styling03.mem_texts_ite' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_texts_ite

/-- info: 'SvelteStyle.Pkg17Styling03.shuffle' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.shuffle

/-- info: 'SvelteStyle.Pkg17Styling03.ruleDiags_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.ruleDiags_parts

/-- info: 'SvelteStyle.Pkg17Styling03.mem_perRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_perRelative

/-- info: 'SvelteStyle.Pkg17Styling03.mem_texts_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_texts_map

/-- info: 'SvelteStyle.Pkg17Styling03.own_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.own_split

/-- info: 'SvelteStyle.Pkg17Styling03.mem_ruleDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_ruleDiags

/-- info: 'SvelteStyle.Pkg17Styling03.parentLone_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.parentLone_cons

/-- info: 'SvelteStyle.Pkg17Styling03.mem_nodesDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.mem_nodesDiags

/-- info: 'SvelteStyle.Pkg17Styling03.reports_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_iff

/-- info: 'SvelteStyle.Pkg17Styling03.reports_modifier_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_modifier_start

/-- info: 'SvelteStyle.Pkg17Styling03.reports_modifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_modifier

/-- info: 'SvelteStyle.Pkg17Styling03.reports_combinator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_combinator

/-- info: 'SvelteStyle.Pkg17Styling03.reports_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_list

/-- info: 'SvelteStyle.Pkg17Styling03.reports_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_declaration

/-- info: 'SvelteStyle.Pkg17Styling03.reports_block_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_block_placement

/-- info: 'SvelteStyle.Pkg17Styling03.reports_global_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_global_placement

/-- info: 'SvelteStyle.Pkg17Styling03.reports_selector_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_selector_list

/-- info: 'SvelteStyle.Pkg17Styling03.reports_type_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_type_after

/-- info: 'SvelteStyle.Pkg17Styling03.reports_selector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_selector

/-- info: 'SvelteStyle.Pkg17Styling03.reports_nesting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_nesting

/-- info: 'SvelteStyle.Pkg17Styling03.reports_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_leading

/-- info: 'SvelteStyle.Pkg17Styling03.Fit.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.Fit.le

/-- info: 'SvelteStyle.Pkg17Styling03.Fit.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.Fit.append

/-- info: 'SvelteStyle.Pkg17Styling03.Fit.items' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.Fit.items

/-- info: 'SvelteStyle.Pkg17Styling03.litStep_le' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.litStep_le

/-- info: 'SvelteStyle.Pkg17Styling03.match_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.match_fit

/-- info: 'SvelteStyle.Pkg17Styling03.Within.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.Within.nil

/-- info: 'SvelteStyle.Pkg17Styling03.Within.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.Within.mono

/-- info: 'SvelteStyle.Pkg17Styling03.Within.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.Within.perm

/-- info: 'SvelteStyle.Pkg17Styling03.Within.flatMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.Within.flatMap

/-- info: 'SvelteStyle.Pkg17Styling03.Within.ofPicks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.Within.ofPicks

/-- info: 'SvelteStyle.Pkg17Styling03.perm_swap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.perm_swap

/-- info: 'SvelteStyle.Pkg17Styling03.simplesNest_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.simplesNest_cons

/-- info: 'SvelteStyle.Pkg17Styling03.simplesNest_perm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.simplesNest_perm

/-- info: 'SvelteStyle.Pkg17Styling03.relsNest_perm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.relsNest_perm

/-- info: 'SvelteStyle.Pkg17Styling03.complexesNest' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.complexesNest

/-- info: 'SvelteStyle.Pkg17Styling03.complexesOf_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.complexesOf_eq

/-- info: 'SvelteStyle.Pkg17Styling03.nestingSpans_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.nestingSpans_eq

/-- info: 'SvelteStyle.Pkg17Styling03.assemble_nest' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.assemble_nest

/-- info: 'SvelteStyle.Pkg17Styling03.typeOf_nest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.typeOf_nest

/-- info: 'SvelteStyle.Pkg17Styling03.attributeOf_nest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.attributeOf_nest

/-- info: 'SvelteStyle.Pkg17Styling03.selector_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.selector_within

/-- info: 'SvelteStyle.Pkg17Styling03.list_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.list_distinct

/-- info: 'SvelteStyle.Pkg17Styling03.distinctNodes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.distinctNodes_iff

/-- info: 'SvelteStyle.Pkg17Styling03.item_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.item_distinct

/-- info: 'SvelteStyle.Pkg17Styling03.sheetOf_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.sheetOf_distinct

/-- info: 'SvelteStyle.Pkg17Styling03.constructFull_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.constructFull_distinct

/-- info: 'SvelteStyle.Pkg17Styling03.reports_nesting_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.reports_nesting_source

/-- info: 'SvelteStyle.Pkg17Styling03.checkAll_reports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.checkAll_reports

/-- info: 'SvelteStyle.Pkg17Styling03.source_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling03.source_rejected
