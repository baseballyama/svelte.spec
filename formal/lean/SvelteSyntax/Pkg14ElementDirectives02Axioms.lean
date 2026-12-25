/-
  The axioms of the theorems of work package 14-element-directives-02 (formal/lean/README.md,
  sec-annex-d-lean-checking). Each `#guard_msgs` fails the build if a theorem depends on anything
  but the three axioms of Lean's core library.
-/
import SvelteSyntax.Pkg14ElementDirectives02
import SvelteSyntax.Pkg14ElementDirectives02Doc
import SvelteSyntax.Pkg14ElementDirectives02Stop
import SvelteSyntax.Pkg14ElementDirectives02Code
import SvelteSyntax.Pkg14ElementDirectives02Fragment
import SvelteSyntax.Pkg14ElementDirectives02Dead
import SvelteSyntax.Pkg14ElementDirectives02Space

/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.Dir.cps_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.Dir.cps_eq
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.partRanges_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.partRanges_iff
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.Dir.rule_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.Dir.rule_eq
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.Dir.part_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.Dir.part_eq
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.Dir.value_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.Dir.value_eq
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.Dir.visible' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.Dir.visible
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.part_star' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.part_star
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mt_part' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mt_part
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mods_exist' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mods_exist
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.Mods.unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.Mods.unique
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mt_mods' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mt_mods
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mt_value' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mt_value
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.dir_none' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.dir_none
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mt_dir' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mt_dir
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.valuePart_exists' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.valuePart_exists
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.value_quote' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.value_quote
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.dir_shape' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.dir_shape
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mt_item' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mt_item
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.picks_val' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.picks_val
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.pick?_last' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.pick?_last
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.Dir.part_label' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.Dir.part_label
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.attrItem_dir' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.attrItem_dir
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mt_ws1' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mt_ws1
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mt_ws1_none' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mt_ws1_none
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mt_attach' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mt_attach
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.attach_shape' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.attach_shape
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mt_attach_item' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mt_attach_item
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.dir_accepted' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.dir_accepted
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.itemAt_of' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.itemAt_of
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.item_unquoted' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.item_unquoted
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.item_quoted' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.item_quoted
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.item_shorthand' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.item_shorthand
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.quoted_same' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.quoted_same
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.attach_item' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.attach_item
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.attach_accepted' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.attach_accepted
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mt_startTag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mt_startTag
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.items_built' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.items_built
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.startTag_built' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.startTag_built
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mt_nameEnd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mt_nameEnd
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.and_end' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.and_end
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mt_element' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mt_element
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.mt_component' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.mt_component
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.known_name' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.known_name
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.items_component' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.items_component
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.node_up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.node_up
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.tag_up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.tag_up
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.item_up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.item_up
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.upClosed.rule' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.upClosed.rule
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.frames_around' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.frames_around
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.stopAt_low' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.stopAt_low
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.run_stop' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.run_stop
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.backWhile_to' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.backWhile_to
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.attach_cp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.attach_cp
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.attach_size' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.attach_size
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.tagAt_attach' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.tagAt_attach
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.skip_attach' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.skip_attach
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.find_none' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.find_none
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.any_none' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.any_none
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.frag_tagCode' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.frag_tagCode
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.frag_specific' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.frag_specific
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.space_tagCode' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.space_tagCode
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.space_specific' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.space_specific
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.space_default' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.space_default
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.no_cont' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.no_cont
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.findSome_first' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.findSome_first
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.int_code' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.int_code
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.rules_none' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.rules_none
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.blk_quiet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.blk_quiet
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.coded_of' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.coded_of
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.frag_code' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.frag_code
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.space_code' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.space_code
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.special_attach' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.special_attach
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.node_attach' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.node_attach
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.attach_fragment' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.attach_fragment
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.NameAt.lt' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.NameAt.lt
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.open_tag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.open_tag
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.open_slash' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.open_slash
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.open_endTag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.open_endTag
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.open_end' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.open_end
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.open_raw' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.open_raw
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.level_of_open' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.level_of_open
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.node_of_open' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.node_of_open
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.named_open' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.named_open
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.options_open' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.options_open
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.item_attach' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.item_attach
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.tag_open' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.tag_open
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.star_stop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.star_stop
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.name_stop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.name_stop
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.UpTo.lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.UpTo.lt
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.ItemOf.dead' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.ItemOf.dead
/-- info: 'SvelteSyntax.Pkg14ElementDirectives02.attach_whitespace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg14ElementDirectives02.attach_whitespace
