/-
  Annex D.4 (SvelteSyntax), work package 13-transitions-02: axiom audit of the syntax of transition and animate directives,
  in the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends
  on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the modules is listed, in file order.
-/
import SvelteSyntax.Pkg13Transitions02
import SvelteSyntax.Pkg13Transitions02Doc
import SvelteSyntax.Pkg13Transitions02Examples

/-- info: 'SvelteSyntax.Pkg13Transitions02.Dir.cps_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Dir.cps_eq

/-- info: 'SvelteSyntax.Pkg13Transitions02.nameRanges_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.nameRanges_iff

/-- info: 'SvelteSyntax.Pkg13Transitions02.charNodes_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.charNodes_nil

/-- info: 'SvelteSyntax.Pkg13Transitions02.charNodes_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.charNodes_cons

/-- info: 'SvelteSyntax.Pkg13Transitions02.char_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.char_rule

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_char_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_char_some

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_char_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_char_none

/-- info: 'SvelteSyntax.Pkg13Transitions02.chars_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.chars_star

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_chars

/-- info: 'SvelteSyntax.Pkg13Transitions02.name_run_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.name_run_exists

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_dirName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_dirName

/-- info: 'SvelteSyntax.Pkg13Transitions02.mod_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mod_rule

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_bars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_bars

/-- info: 'SvelteSyntax.Pkg13Transitions02.bars_exist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.bars_exist

/-- info: 'SvelteSyntax.Pkg13Transitions02.ws_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.ws_le

/-- info: 'SvelteSyntax.Pkg13Transitions02.valuePart_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.valuePart_exists

/-- info: 'SvelteSyntax.Pkg13Transitions02.value_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.value_rule

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_quote

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_value

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_value_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_value_none

/-- info: 'SvelteSyntax.Pkg13Transitions02.litAt_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.litAt_split

/-- info: 'SvelteSyntax.Pkg13Transitions02.litAt_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.litAt_append

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_rest

/-- info: 'SvelteSyntax.Pkg13Transitions02.animate_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.animate_rule

/-- info: 'SvelteSyntax.Pkg13Transitions02.transition_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.transition_rule

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_kind

/-- info: 'SvelteSyntax.Pkg13Transitions02.len_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.len_pos

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_dir_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_dir_of

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_dir

/-- info: 'SvelteSyntax.Pkg13Transitions02.prefixed_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.prefixed_of

/-- info: 'SvelteSyntax.Pkg13Transitions02.dir_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.dir_shape

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_item

/-- info: 'SvelteSyntax.Pkg13Transitions02.picks_val' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.picks_val

/-- info: 'SvelteSyntax.Pkg13Transitions02.pick?_find' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.pick?_find

/-- info: 'SvelteSyntax.Pkg13Transitions02.valueOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.valueOf_eq

/-- info: 'SvelteSyntax.Pkg13Transitions02.directive_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.directive_eq

/-- info: 'SvelteSyntax.Pkg13Transitions02.bars_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.bars_pos

/-- info: 'SvelteSyntax.Pkg13Transitions02.attrItem_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.attrItem_dir

/-- info: 'SvelteSyntax.Pkg13Transitions02.dir_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.dir_accepted

/-- info: 'SvelteSyntax.Pkg13Transitions02.itemAt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.itemAt_of

/-- info: 'SvelteSyntax.Pkg13Transitions02.item_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.item_unquoted

/-- info: 'SvelteSyntax.Pkg13Transitions02.item_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.item_quoted

/-- info: 'SvelteSyntax.Pkg13Transitions02.item_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.item_none

/-- info: 'SvelteSyntax.Pkg13Transitions02.forms_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.forms_agree

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_startTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_startTag

/-- info: 'SvelteSyntax.Pkg13Transitions02.ws_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.ws_start

/-- info: 'SvelteSyntax.Pkg13Transitions02.and_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.and_known

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_element

/-- info: 'SvelteSyntax.Pkg13Transitions02.mt_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.mt_component

/-- info: 'SvelteSyntax.Pkg13Transitions02.parseForest_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.parseForest_of

/-- info: 'SvelteSyntax.Pkg13Transitions02.element_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.element_regular

/-- info: 'SvelteSyntax.Pkg13Transitions02.tagged_selfClosing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.tagged_selfClosing

/-- info: 'SvelteSyntax.Pkg13Transitions02.known_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.known_name

/-- info: 'SvelteSyntax.Pkg13Transitions02.element_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.element_special

/-- info: 'SvelteSyntax.Pkg13Transitions02.dir_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.dir_component

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.run_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.run_of

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.ws_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.ws_of

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.name_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.name_of

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.head_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.head_quoted

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.head_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.head_plain

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.head_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.head_short

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.head_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.head_dynamic

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.braced_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.braced_quoted

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.braced_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.braced_plain

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.braced_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.braced_dynamic

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.end_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.end_plain

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.end_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.end_dynamic

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.agrees_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.agrees_of

/-- info: 'SvelteSyntax.Pkg13Transitions02.Examples.input_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg13Transitions02.Examples.input_agrees
