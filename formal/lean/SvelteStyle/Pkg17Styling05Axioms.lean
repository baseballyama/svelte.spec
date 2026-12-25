/-
  Annex D.8 (SvelteStyle), work package 17-styling-05: axiom audit (sec-annex-d-lean-checking).
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file
  order.
-/
import SvelteStyle.Pkg17Styling05Examples

/-- info: 'SvelteStyle.Pkg17Styling05.simples_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.simples_nil

/-- info: 'SvelteStyle.Pkg17Styling05.empty_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.empty_append

/-- info: 'SvelteStyle.Pkg17Styling05.simples_basic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.simples_basic

/-- info: 'SvelteStyle.Pkg17Styling05.simples_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.simples_has

/-- info: 'SvelteStyle.Pkg17Styling05.simples_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.simples_is

/-- info: 'SvelteStyle.Pkg17Styling05.simples_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.simples_not

/-- info: 'SvelteStyle.Pkg17Styling05.simples_nest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.simples_nest

/-- info: 'SvelteStyle.Pkg17Styling05.simples_nest_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.simples_nest_top

/-- info: 'SvelteStyle.Pkg17Styling05.simples_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.simples_block

/-- info: 'SvelteStyle.Pkg17Styling05.simples_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.simples_global

/-- info: 'SvelteStyle.Pkg17Styling05.globalFM_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.globalFM_succ

/-- info: 'SvelteStyle.Pkg17Styling05.cR_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.cR_cons

/-- info: 'SvelteStyle.Pkg17Styling05.cR_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.cR_append

/-- info: 'SvelteStyle.Pkg17Styling05.cR_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.cR_mem

/-- info: 'SvelteStyle.Pkg17Styling05.cL_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.cL_mem

/-- info: 'SvelteStyle.Pkg17Styling05.cT_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.cT_mem

/-- info: 'SvelteStyle.Pkg17Styling05.cT_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.cT_filter

/-- info: 'SvelteStyle.Pkg17Styling05.cS_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.cS_mono

/-- info: 'SvelteStyle.Pkg17Styling05.cL_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.cL_mono

/-- info: 'SvelteStyle.Pkg17Styling05.cR_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.cR_mono

/-- info: 'SvelteStyle.Pkg17Styling05.cT_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.cT_mono

/-- info: 'SvelteStyle.Pkg17Styling05.gCost_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.gCost_le

/-- info: 'SvelteStyle.Pkg17Styling05.gCost_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.gCost_tail

/-- info: 'SvelteStyle.Pkg17Styling05.gCost_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.gCost_drop

/-- info: 'SvelteStyle.Pkg17Styling05.cR_truncate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.cR_truncate

/-- info: 'SvelteStyle.Pkg17Styling05.cR_comb' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.cR_comb

/-- info: 'SvelteStyle.Pkg17Styling05.cR_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.cR_matching

/-- info: 'SvelteStyle.Pkg17Styling05.global_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.global_stable

/-- info: 'SvelteStyle.Pkg17Styling05.every_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.every_stable

/-- info: 'SvelteStyle.Pkg17Styling05.range_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.range_split

/-- info: 'SvelteStyle.Pkg17Styling05.includeSelf_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.includeSelf_stable

/-- info: 'SvelteStyle.Pkg17Styling05.all_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.all_stable

/-- info: 'SvelteStyle.Pkg17Styling05.range_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.range_all

/-- info: 'SvelteStyle.Pkg17Styling05.apply_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.apply_fuel

/-- info: 'SvelteStyle.Pkg17Styling05.might_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.might_fuel

/-- info: 'SvelteStyle.Pkg17Styling05.glob_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.glob_fuel

/-- info: 'SvelteStyle.Pkg17Styling05.glob_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.glob_all

/-- info: 'SvelteStyle.Pkg17Styling05.slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.slice

/-- info: 'SvelteStyle.Pkg17Styling05.applies_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.applies_nil

/-- info: 'SvelteStyle.Pkg17Styling05.combs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.combs

/-- info: 'SvelteStyle.Pkg17Styling05.sib_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.sib_any

/-- info: 'SvelteStyle.Pkg17Styling05.one_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.one_sel

/-- info: 'SvelteStyle.Pkg17Styling05.comb_bwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.comb_bwd

/-- info: 'SvelteStyle.Pkg17Styling05.comb_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.comb_fwd

/-- info: 'SvelteStyle.Pkg17Styling05.applies_bwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.applies_bwd

/-- info: 'SvelteStyle.Pkg17Styling05.applies_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.applies_fwd

/-- info: 'SvelteStyle.Pkg17Styling05.includeSelf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.includeSelf_iff

/-- info: 'SvelteStyle.Pkg17Styling05.simples_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.simples_comb

/-- info: 'SvelteStyle.Pkg17Styling05.might_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.might_comb

/-- info: 'SvelteStyle.Pkg17Styling05.fwd_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.fwd_comb

/-- info: 'SvelteStyle.Pkg17Styling05.star_might' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.star_might

/-- info: 'SvelteStyle.Pkg17Styling05.below_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.below_iff

/-- info: 'SvelteStyle.Pkg17Styling05.hasArg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.hasArg_iff

/-- info: 'SvelteStyle.Pkg17Styling05.argRes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.argRes_iff

/-- info: 'SvelteStyle.Pkg17Styling05.nestArg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.nestArg_iff

/-- info: 'SvelteStyle.Pkg17Styling05.someOf_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.someOf_iff

/-- info: 'SvelteStyle.Pkg17Styling05.simples_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.simples_iff

/-- info: 'SvelteStyle.Pkg17Styling05.might_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.might_iff

/-- info: 'SvelteStyle.Pkg17Styling05.might_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.might_global

/-- info: 'SvelteStyle.Pkg17Styling05.might_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.might_split

/-- info: 'SvelteStyle.Pkg17Styling05.has_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.has_iff

/-- info: 'SvelteStyle.Pkg17Styling05.has_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.has_single

/-- info: 'SvelteStyle.Pkg17Styling05.is_where_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.is_where_iff

/-- info: 'SvelteStyle.Pkg17Styling05.not_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.not_iff

/-- info: 'SvelteStyle.Pkg17Styling05.nest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.nest_iff

/-- info: 'SvelteStyle.Pkg17Styling05.truncate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.truncate_eq

/-- info: 'SvelteStyle.Pkg17Styling05.lastKeep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.lastKeep

/-- info: 'SvelteStyle.Pkg17Styling05.truncate_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.truncate_step

/-- info: 'SvelteStyle.Pkg17Styling05.truncate_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.truncate_cons

/-- info: 'SvelteStyle.Pkg17Styling05.nested_as_preceded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.nested_as_preceded

/-- info: 'SvelteStyle.Pkg17Styling05.nestRel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.nestRel_iff

/-- info: 'SvelteStyle.Pkg17Styling05.nested_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.nested_single

/-- info: 'SvelteStyle.Pkg17Styling05.before_nest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.before_nest

/-- info: 'SvelteStyle.Pkg17Styling05.wL_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.wL_length

/-- info: 'SvelteStyle.Pkg17Styling05.wR_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.wR_length

/-- info: 'SvelteStyle.Pkg17Styling05.wS_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.wS_length

/-- info: 'SvelteStyle.Pkg17Styling05.wItems_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.wItems_length

/-- info: 'SvelteStyle.Pkg17Styling05.mem_occS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.mem_occS

/-- info: 'SvelteStyle.Pkg17Styling05.mem_occR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.mem_occR

/-- info: 'SvelteStyle.Pkg17Styling05.mem_occL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.mem_occL

/-- info: 'SvelteStyle.Pkg17Styling05.occL_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.occL_closed

/-- info: 'SvelteStyle.Pkg17Styling05.occR_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.occR_closed

/-- info: 'SvelteStyle.Pkg17Styling05.occS_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.occS_closed

/-- info: 'SvelteStyle.Pkg17Styling05.occItems_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.occItems_closed

/-- info: 'SvelteStyle.Pkg17Styling05.Distinct.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.Distinct.inj

/-- info: 'SvelteStyle.Pkg17Styling05.Below.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.Below.head

/-- info: 'SvelteStyle.Pkg17Styling05.Below.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.Below.cons

/-- info: 'SvelteStyle.Pkg17Styling05.mem_wL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.mem_wL

/-- info: 'SvelteStyle.Pkg17Styling05.mem_wR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.mem_wR

/-- info: 'SvelteStyle.Pkg17Styling05.mem_wS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.mem_wS

/-- info: 'SvelteStyle.Pkg17Styling05.size_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.size_arg

/-- info: 'SvelteStyle.Pkg17Styling05.mem_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.mem_below

/-- info: 'SvelteStyle.Pkg17Styling05.mem_wItems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.mem_wItems

/-- info: 'SvelteStyle.Pkg17Styling05.Below.visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.Below.visits

/-- info: 'SvelteStyle.Pkg17Styling05.reported_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.reported_iff

/-- info: 'SvelteStyle.Pkg17Styling05.get_tail' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.get_tail

/-- info: 'SvelteStyle.Pkg17Styling05.descNode_in' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.descNode_in

/-- info: 'SvelteStyle.Pkg17Styling05.descFrags_in' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.descFrags_in

/-- info: 'SvelteStyle.Pkg17Styling05.descOpt_in' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.descOpt_in

/-- info: 'SvelteStyle.Pkg17Styling05.descFrag_in' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.descFrag_in

/-- info: 'SvelteStyle.Pkg17Styling05.descendants_in' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.descendants_in

/-- info: 'SvelteStyle.Pkg17Styling05.ancestors_in' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.ancestors_in

/-- info: 'SvelteStyle.Pkg17Styling05.nodeElems_desc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.nodeElems_desc

/-- info: 'SvelteStyle.Pkg17Styling05.fragsElems_desc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.fragsElems_desc

/-- info: 'SvelteStyle.Pkg17Styling05.optElems_desc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.optElems_desc

/-- info: 'SvelteStyle.Pkg17Styling05.fragElems_desc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.fragElems_desc

/-- info: 'SvelteStyle.Pkg17Styling05.descFrag_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.descFrag_mem

/-- info: 'SvelteStyle.Pkg17Styling05.descFrags_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.descFrags_mem

/-- info: 'SvelteStyle.Pkg17Styling05.descNode_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.descNode_up

/-- info: 'SvelteStyle.Pkg17Styling05.mem_elements' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.mem_elements

/-- info: 'SvelteStyle.Pkg17Styling05.entries_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.entries_append

/-- info: 'SvelteStyle.Pkg17Styling05.entries_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.entries_nil

/-- info: 'SvelteStyle.Pkg17Styling05.entries_probably' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.entries_probably

/-- info: 'SvelteStyle.Pkg17Styling05.entries_ite' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.entries_ite

/-- info: 'SvelteStyle.Pkg17Styling05.entries_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.entries_comp

/-- info: 'SvelteStyle.Pkg17Styling05.entries_el' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.entries_el

/-- info: 'SvelteStyle.Pkg17Styling05.nestedFrags_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.nestedFrags_in

/-- info: 'SvelteStyle.Pkg17Styling05.nestedOpt_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.nestedOpt_in

/-- info: 'SvelteStyle.Pkg17Styling05.scanFwd_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.scanFwd_in

/-- info: 'SvelteStyle.Pkg17Styling05.scanBwd_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.scanBwd_in

/-- info: 'SvelteStyle.Pkg17Styling05.scanOne_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.scanOne_in

/-- info: 'SvelteStyle.Pkg17Styling05.nestedFix_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.nestedFix_in

/-- info: 'SvelteStyle.Pkg17Styling05.sibScan_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.sibScan_in

/-- info: 'SvelteStyle.Pkg17Styling05.siblings_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.siblings_in

/-- info: 'SvelteStyle.Pkg17Styling05.sibsIn_fixZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.sibsIn_fixZ

/-- info: 'SvelteStyle.Pkg17Styling05.good_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.good_append

/-- info: 'SvelteStyle.Pkg17Styling05.good_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.good_empty

/-- info: 'SvelteStyle.Pkg17Styling05.good_foldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.good_foldl

/-- info: 'SvelteStyle.Pkg17Styling05.good_collect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.good_collect

/-- info: 'SvelteStyle.Pkg17Styling05.good_someOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.good_someOf

/-- info: 'SvelteStyle.Pkg17Styling05.good_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.good_used

/-- info: 'SvelteStyle.Pkg17Styling05.args_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.args_of

/-- info: 'SvelteStyle.Pkg17Styling05.args_truncate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.args_truncate

/-- info: 'SvelteStyle.Pkg17Styling05.args_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.args_matching

/-- info: 'SvelteStyle.Pkg17Styling05.deep_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.deep_occ

/-- info: 'SvelteStyle.Pkg17Styling05.deepR_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.deepR_occ

/-- info: 'SvelteStyle.Pkg17Styling05.deepS_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.deepS_occ

/-- info: 'SvelteStyle.Pkg17Styling05.good_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.good_not

/-- info: 'SvelteStyle.Pkg17Styling05.range_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.range_sub

/-- info: 'SvelteStyle.Pkg17Styling05.marks_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.marks_good

/-- info: 'SvelteStyle.Pkg17Styling05.matching_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.matching_cost

/-- info: 'SvelteStyle.Pkg17Styling05.items_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.items_good

/-- info: 'SvelteStyle.Pkg17Styling05.used_why' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.used_why

/-- info: 'SvelteStyle.Pkg17Styling05.els_why' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.els_why

/-- info: 'SvelteStyle.Pkg17Styling05.global_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.global_free

/-- info: 'SvelteStyle.Pkg17Styling05.every_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.every_free

/-- info: 'SvelteStyle.Pkg17Styling05.list_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.list_free

/-- info: 'SvelteStyle.Pkg17Styling05.applies_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.applies_alone

/-- info: 'SvelteStyle.Pkg17Styling05.glob_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.glob_alone

/-- info: 'SvelteStyle.Pkg17Styling05.rulesIn_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.rulesIn_occ

/-- info: 'SvelteStyle.Pkg17Styling05.ruleAt_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.ruleAt_occ

/-- info: 'SvelteStyle.Pkg17Styling05.Visits.occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.Visits.occ

/-- info: 'SvelteStyle.Pkg17Styling05.warnings_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.warnings_iff

/-- info: 'SvelteStyle.Pkg17Styling05.warnings_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.warnings_length

/-- info: 'SvelteStyle.Pkg17Styling05.wL_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.wL_sub

/-- info: 'SvelteStyle.Pkg17Styling05.wR_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.wR_sub

/-- info: 'SvelteStyle.Pkg17Styling05.wS_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.wS_sub

/-- info: 'SvelteStyle.Pkg17Styling05.wItems_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.wItems_sub

/-- info: 'SvelteStyle.Pkg17Styling05.warnings_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.warnings_once

/-- info: 'SvelteStyle.Pkg17Styling05.not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.not_reported

/-- info: 'SvelteStyle.Pkg17Styling05.step_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.step_used

/-- info: 'SvelteStyle.Pkg17Styling05.global_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.global_not_reported

/-- info: 'SvelteStyle.Pkg17Styling05.exempt_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.exempt_not_reported

/-- info: 'SvelteStyle.Pkg17Styling05.global_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.global_arguments

/-- info: 'SvelteStyle.Pkg17Styling05.not_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.not_arguments

/-- info: 'SvelteStyle.Pkg17Styling05.unused_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.unused_of

/-- info: 'SvelteStyle.Pkg17Styling05.in_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.in_is

/-- info: 'SvelteStyle.Pkg17Styling05.glob_of_globalish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.glob_of_globalish

/-- info: 'SvelteStyle.Pkg17Styling05.glob_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.glob_comb

/-- info: 'SvelteStyle.Pkg17Styling05.scoped_part_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.scoped_part_reported

/-- info: 'SvelteStyle.Pkg17Styling05.itemsCost_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.itemsCost_mem

/-- info: 'SvelteStyle.Pkg17Styling05.ruleAt_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.ruleAt_cost

/-- info: 'SvelteStyle.Pkg17Styling05.els_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.els_append

/-- info: 'SvelteStyle.Pkg17Styling05.apply_marks_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.apply_marks_self

/-- info: 'SvelteStyle.Pkg17Styling05.prune_base_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.prune_base_here

/-- info: 'SvelteStyle.Pkg17Styling05.prune_nested_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.prune_nested_els

/-- info: 'SvelteStyle.Pkg17Styling05.prune_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.prune_base

/-- info: 'SvelteStyle.Pkg17Styling05.entry_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.entry_marks

/-- info: 'SvelteStyle.Pkg17Styling05.nested_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.nested_alone

/-- info: 'SvelteStyle.Pkg17Styling05.list_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.list_entry

/-- info: 'SvelteStyle.Pkg17Styling05.list_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.list_split

/-- info: 'SvelteStyle.Pkg17Styling05.KeptAt.ruleAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.KeptAt.ruleAt

/-- info: 'SvelteStyle.Pkg17Styling05.effItems_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.effItems_sub

/-- info: 'SvelteStyle.Pkg17Styling05.KeptAt.effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.KeptAt.effective

/-- info: 'SvelteStyle.Pkg17Styling05.nested_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.nested_parent

/-- info: 'SvelteStyle.Pkg17Styling05.nested_global_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.nested_global_parent

/-- info: 'SvelteStyle.Pkg17Styling05.mark_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.mark_pos

/-- info: 'SvelteStyle.Pkg17Styling05.mark_kids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.mark_kids

/-- info: 'SvelteStyle.Pkg17Styling05.mark_bears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.mark_bears

/-- info: 'SvelteStyle.Pkg17Styling05.document_bears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.document_bears

/-- info: 'SvelteStyle.Pkg17Styling05.render_bears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.render_bears

/-- info: 'SvelteStyle.Pkg17Styling05.back_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.back_iff

/-- info: 'SvelteStyle.Pkg17Styling05.comment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.comment_iff

/-- info: 'SvelteStyle.Pkg17Styling05.ignore_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.ignore_iff

/-- info: 'SvelteStyle.Pkg17Styling05.topBefore_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.topBefore_eq

/-- info: 'SvelteStyle.Pkg17Styling05.Examples.no_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.Examples.no_context

/-- info: 'SvelteStyle.Pkg17Styling05.Examples.comment_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.Examples.comment_example

/-- info: 'SvelteStyle.Pkg17Styling05.entry_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.entry_reported

/-- info: 'SvelteStyle.Pkg17Styling05.rootHas_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.rootHas_plain

/-- info: 'SvelteStyle.Pkg17Styling05.truncate_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.truncate_keeps

/-- info: 'SvelteStyle.Pkg17Styling05.matching_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.matching_keeps

/-- info: 'SvelteStyle.Pkg17Styling05.DistinctEls.inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.DistinctEls.inj

/-- info: 'SvelteStyle.Pkg17Styling05.render_takes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.render_takes

/-- info: 'SvelteStyle.Pkg17Styling05.Examples.none_takes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling05.Examples.none_takes
