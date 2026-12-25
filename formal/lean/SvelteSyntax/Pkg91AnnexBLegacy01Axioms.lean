/-
  Annex D.7, work package 91-annex-b-legacy-01: the axioms that the theorems of the package depend
  on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteSyntax.Pkg91AnnexBLegacy01Doc

/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_lit_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_lit_some
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_lit_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_lit_none
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.litAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.litAt_one
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.litAt_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.litAt_head
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_ws
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_ref
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.ref_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.ref_env
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.litKnown_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.litKnown_sound
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.ends_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.ends_none
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.ends_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.ends_some
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.starKnown_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.starKnown_sound
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.known_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.known_sound
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.fails
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.matches_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.matches_ref
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.Dir.cps_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.Dir.cps_eq
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.Dir.rule_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.Dir.rule_eq
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.Dir.visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.Dir.visible
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.Dir.rule_shape' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.Dir.rule_shape
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.agrees_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.agrees_lit
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.nameRanges_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.nameRanges_iff
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.Run.unique' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.Run.unique
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.wsRun_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.wsRun_iff
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.ws_run_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.ws_run_exists
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.cls_name_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.cls_name_some
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.cls_name_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.cls_name_none
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.name_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.name_star
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.name_run_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.name_run_exists
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.name_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.name_rule
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_name
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_name_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_name_opt
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_not_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_not_quote
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.hidden_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.hidden_value
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.valuePart_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.valuePart_exists
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_value
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.dir_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.dir_none
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_dir
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.dir_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.dir_shape
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_item
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.str_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.str_self
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.attrItem_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.attrItem_dir
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_braced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_braced
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_braced_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_braced_none
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.endRanges_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.endRanges_iff
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_end
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.value_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.value_unquoted
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.cls_quote_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.cls_quote_none
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.value_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.value_quoted
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.attrValue_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.attrValue_unquoted
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.attrValue_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.attrValue_quoted
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.ItemAt.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.ItemAt.unique
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.dir_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.dir_accepted
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.itemAt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.itemAt_of
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.item_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.item_unquoted
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.item_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.item_quoted
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.item_shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.item_shorthand
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.quoted_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.quoted_same
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.unnamed
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_startTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_startTag
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.ws_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.ws_start
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.and_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.and_known
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_element
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_component
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.parseForest_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.parseForest_of
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.element_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.element_regular
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.element_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.element_component
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.tagged_selfClosing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.tagged_selfClosing
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.known_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.known_name
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.element_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.element_special
/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.dir_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.dir_component

/-- info: 'SvelteSyntax.Pkg91AnnexBLegacy01.mt_not_brace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg91AnnexBLegacy01.mt_not_brace
