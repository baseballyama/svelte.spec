/-
  Annex D.8 (SvelteStyle), work package 17-styling-04: axiom audit (sec-annex-d-lean-checking).
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file
  order.
-/
import SvelteStyle.Pkg17Styling04Words
import SvelteStyle.Pkg17Styling04
import SvelteStyle.Pkg17Styling04Gather
import SvelteStyle.Pkg17Styling04Prune
import SvelteStyle.Pkg17Styling04Examples


/-- info: 'SvelteStyle.Pkg17Styling04.doneW_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.doneW_append

/-- info: 'SvelteStyle.Pkg17Styling04.lastW_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.lastW_append

/-- info: 'SvelteStyle.Pkg17Styling04.splitOnP_words' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.splitOnP_words

/-- info: 'SvelteStyle.Pkg17Styling04.wsSplit_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.wsSplit_words

/-- info: 'SvelteStyle.Pkg17Styling04.noWs_words' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.noWs_words

/-- info: 'SvelteStyle.Pkg17Styling04.words_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.words_split

/-- info: 'SvelteStyle.Pkg17Styling04.words_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.words_iff

/-- info: 'SvelteStyle.Pkg17Styling04.mem_wsSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.mem_wsSplit

/-- info: 'SvelteStyle.Pkg17Styling04.isPrefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.isPrefix_iff

/-- info: 'SvelteStyle.Pkg17Styling04.isSuffix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.isSuffix_iff

/-- info: 'SvelteStyle.Pkg17Styling04.isInfix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.isInfix_iff

/-- info: 'SvelteStyle.Pkg17Styling04.dash_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.dash_iff

/-- info: 'SvelteStyle.Pkg17Styling04.testAttribute_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.testAttribute_iff

/-- info: 'SvelteStyle.Pkg17Styling04.startsWs_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.startsWs_words

/-- info: 'SvelteStyle.Pkg17Styling04.endsWs_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.endsWs_last

/-- info: 'SvelteStyle.Pkg17Styling04.mem_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.mem_ext

/-- info: 'SvelteStyle.Pkg17Styling04.step_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.step_words

/-- info: 'SvelteStyle.Pkg17Styling04.concats_append_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.concats_append_step

/-- info: 'SvelteStyle.Pkg17Styling04.run_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.run_words

/-- info: 'SvelteStyle.Pkg17Styling04.possibleValues_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.possibleValues_run

/-- info: 'SvelteStyle.Pkg17Styling04.possible_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.possible_words

/-- info: 'SvelteStyle.Pkg17Styling04.space_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.space_needed

/-- info: 'SvelteStyle.Pkg17Styling04.toLower_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.toLower_idem

/-- info: 'SvelteStyle.Pkg17Styling04.lower_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.lower_lower

/-- info: 'SvelteStyle.Pkg17Styling04.toLower_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.toLower_eq

/-- info: 'SvelteStyle.Pkg17Styling04.mem_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.mem_lower

/-- info: 'SvelteStyle.Pkg17Styling04.ciEq_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.ciEq_trans

/-- info: 'SvelteStyle.Pkg17Styling04.ciEq_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.ciEq_symm

/-- info: 'SvelteStyle.Pkg17Styling04.shared_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.shared_eq

/-- info: 'SvelteStyle.Pkg17Styling04.loop_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.loop_clause

/-- info: 'SvelteStyle.Pkg17Styling04.amm_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.amm_clause

/-- info: 'SvelteStyle.Pkg17Styling04.ne_incl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.ne_incl

/-- info: 'SvelteStyle.Pkg17Styling04.clause_gives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.clause_gives

/-- info: 'SvelteStyle.Pkg17Styling04.clause_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.clause_step

/-- info: 'SvelteStyle.Pkg17Styling04.amm_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.amm_iff

/-- info: 'SvelteStyle.Pkg17Styling04.amm_gives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.amm_gives

/-- info: 'SvelteStyle.Pkg17Styling04.once_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.once_unique

/-- info: 'SvelteStyle.Pkg17Styling04.amm_iff_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.amm_iff_once

/-- info: 'SvelteStyle.Pkg17Styling04.amm_iff_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.amm_iff_shared

/-- info: 'SvelteStyle.Pkg17Styling04.might_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.might_iff

/-- info: 'SvelteStyle.Pkg17Styling04.raw_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.raw_step

/-- info: 'SvelteStyle.Pkg17Styling04.compound_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.compound_step

/-- info: 'SvelteStyle.Pkg17Styling04.type_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.type_iff

/-- info: 'SvelteStyle.Pkg17Styling04.pseudo_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.pseudo_skip

/-- info: 'SvelteStyle.Pkg17Styling04.class_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.class_iff

/-- info: 'SvelteStyle.Pkg17Styling04.class_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.class_static

/-- info: 'SvelteStyle.Pkg17Styling04.class_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.class_dynamic

/-- info: 'SvelteStyle.Pkg17Styling04.class_directive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.class_directive

/-- info: 'SvelteStyle.Pkg17Styling04.spread_might' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.spread_might

/-- info: 'SvelteStyle.Pkg17Styling04.spread_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.spread_simple

/-- info: 'SvelteStyle.Pkg17Styling04.id_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.id_only

/-- info: 'SvelteStyle.Pkg17Styling04.id_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.id_iff

/-- info: 'SvelteStyle.Pkg17Styling04.boolean_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.boolean_iff

/-- info: 'SvelteStyle.Pkg17Styling04.attribute_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.attribute_iff

/-- info: 'SvelteStyle.Pkg17Styling04.attribute_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.attribute_present

/-- info: 'SvelteStyle.Pkg17Styling04.bind_might' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.bind_might

/-- info: 'SvelteStyle.Pkg17Styling04.style_might' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.style_might

/-- info: 'SvelteStyle.Pkg17Styling04.ci_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.ci_iff

/-- info: 'SvelteStyle.Pkg17Styling04.attribute_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.attribute_case

/-- info: 'SvelteStyle.Pkg17Styling04.open_might' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.open_might

/-- info: 'SvelteStyle.Pkg17Styling04.unionJ_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.unionJ_some

/-- info: 'SvelteStyle.Pkg17Styling04.foldl_unionJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.foldl_unionJ

/-- info: 'SvelteStyle.Pkg17Styling04.gather_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.gather_arr

/-- info: 'SvelteStyle.Pkg17Styling04.gather_inArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.gather_inArray

/-- info: 'SvelteStyle.Pkg17Styling04.gather_and_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.gather_and_array

/-- info: 'SvelteStyle.Pkg17Styling04.gather_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.gather_object

/-- info: 'SvelteStyle.Pkg17Styling04.joined_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.joined_known

/-- info: 'SvelteStyle.Pkg17Styling04.single_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.single_run

/-- info: 'SvelteStyle.Pkg17Styling04.single_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.single_unknown

/-- info: 'SvelteStyle.Pkg17Styling04.single_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.single_mem

/-- info: 'SvelteStyle.Pkg17Styling04.length_eraseDups_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.length_eraseDups_le

/-- info: 'SvelteStyle.Pkg17Styling04.single_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.single_words

/-- info: 'SvelteStyle.Pkg17Styling04.gather_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.gather_top

/-- info: 'SvelteStyle.Pkg17Styling04.class_array_might' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.class_array_might

/-- info: 'SvelteStyle.Pkg17Styling04.class_array_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.class_array_iff

/-- info: 'SvelteStyle.Pkg17Styling04.unknown_chunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.unknown_chunk

/-- info: 'SvelteStyle.Pkg17Styling04.class_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.class_unknown

/-- info: 'SvelteStyle.Pkg17Styling04.class_variable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.class_variable

/-- info: 'SvelteStyle.Pkg17Styling04.class_concat_might' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.class_concat_might

/-- info: 'SvelteStyle.Pkg17Styling04.class_concat_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.class_concat_only

/-- info: 'SvelteStyle.Pkg17Styling04.at_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.at_values

/-- info: 'SvelteStyle.Pkg17Styling04.and_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.and_values

/-- info: 'SvelteStyle.Pkg17Styling04.falsy_possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.falsy_possible

/-- info: 'SvelteStyle.Pkg17Styling04.falsy_might' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.falsy_might

/-- info: 'SvelteStyle.Pkg17Styling04.ordinary_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.ordinary_ne

/-- info: 'SvelteStyle.Pkg17Styling04.plain_not_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.plain_not_global

/-- info: 'SvelteStyle.Pkg17Styling04.plain_not_globalFM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.plain_not_globalFM

/-- info: 'SvelteStyle.Pkg17Styling04.plain_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.plain_apply

/-- info: 'SvelteStyle.Pkg17Styling04.plain_applySelector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.plain_applySelector

/-- info: 'SvelteStyle.Pkg17Styling04.plain_afterBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.plain_afterBlock

/-- info: 'SvelteStyle.Pkg17Styling04.foldl_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.foldl_spec

/-- info: 'SvelteStyle.Pkg17Styling04.plain_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.plain_rule

/-- info: 'SvelteStyle.Pkg17Styling04.plain_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.plain_items

/-- info: 'SvelteStyle.Pkg17Styling04.prune_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.prune_simple

/-- info: 'SvelteStyle.Pkg17Styling04.pseudo_no_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.pseudo_no_condition

/-- info: 'SvelteStyle.Pkg17Styling04.Examples.boolean_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.Examples.boolean_class

/-- info: 'SvelteStyle.Pkg17Styling04.Examples.boolean_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.Examples.boolean_style

/-- info: 'SvelteStyle.Pkg17Styling04.Examples.upper_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.Examples.upper_flag

/-- info: 'SvelteStyle.Pkg17Styling04.Examples.unknown_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.Examples.unknown_example

/-- info: 'SvelteStyle.Pkg17Styling04.Examples.once_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.Examples.once_id

/-- info: 'SvelteStyle.Pkg17Styling04.Examples.id_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.Examples.id_example

/-- info: 'SvelteStyle.Pkg17Styling04.Examples.boolean_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.Examples.boolean_example

/-- info: 'SvelteStyle.Pkg17Styling04.Examples.static_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.Examples.static_example

/-- info: 'SvelteStyle.Pkg17Styling04.Examples.concat_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.Examples.concat_example

/-- info: 'SvelteStyle.Pkg17Styling04.Examples.array_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.Examples.array_example

/-- info: 'SvelteStyle.Pkg17Styling04.Examples.falsy_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.Examples.falsy_example

/-- info: 'SvelteStyle.Pkg17Styling04.Examples.prune_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.Examples.prune_example

/-- info: 'SvelteStyle.Pkg17Styling04.spread_gives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.spread_gives

/-- info: 'SvelteStyle.Pkg17Styling04.tagIs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.tagIs_iff

/-- info: 'SvelteStyle.Pkg17Styling04.isDyn_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.isDyn_iff

/-- info: 'SvelteStyle.Pkg17Styling04.bind_might_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.bind_might_once

/-- info: 'SvelteStyle.Pkg17Styling04.Examples.bind_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling04.Examples.bind_order
