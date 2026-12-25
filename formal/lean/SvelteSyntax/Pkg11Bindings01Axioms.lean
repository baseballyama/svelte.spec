/-
  Annex D.4 (SvelteSyntax), work package 11-bindings-01: axiom audit of the bind directives of a source text, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules is listed, in file order.
-/
import SvelteSyntax.Pkg11Bindings01
import SvelteSyntax.Pkg11Bindings01Doc
import SvelteSyntax.Pkg11Bindings01Examples

/-- info: 'SvelteSyntax.Pkg11Bindings01.bindCps_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.bindCps_eq

/-- info: 'SvelteSyntax.Pkg11Bindings01.nameRanges_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.nameRanges_iff

/-- info: 'SvelteSyntax.Pkg11Bindings01.Run.unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Run.unique

/-- info: 'SvelteSyntax.Pkg11Bindings01.wsRun_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.wsRun_iff

/-- info: 'SvelteSyntax.Pkg11Bindings01.litAt_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.litAt_at

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_lit_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_lit_some

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_lit_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_lit_none

/-- info: 'SvelteSyntax.Pkg11Bindings01.litAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.litAt_one

/-- info: 'SvelteSyntax.Pkg11Bindings01.litAt_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.litAt_head

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_ws

/-- info: 'SvelteSyntax.Pkg11Bindings01.ws_run_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.ws_run_exists

/-- info: 'SvelteSyntax.Pkg11Bindings01.cls_name_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.cls_name_some

/-- info: 'SvelteSyntax.Pkg11Bindings01.cls_name_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.cls_name_none

/-- info: 'SvelteSyntax.Pkg11Bindings01.name_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.name_star

/-- info: 'SvelteSyntax.Pkg11Bindings01.name_run_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.name_run_exists

/-- info: 'SvelteSyntax.Pkg11Bindings01.name_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.name_rule

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_name

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_name_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_name_opt

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_not_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_not_quote

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_ref

/-- info: 'SvelteSyntax.Pkg11Bindings01.ref_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.ref_env

/-- info: 'SvelteSyntax.Pkg11Bindings01.hidden_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.hidden_value

/-- info: 'SvelteSyntax.Pkg11Bindings01.valuePart_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.valuePart_exists

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_value

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_bind

/-- info: 'SvelteSyntax.Pkg11Bindings01.bind_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.bind_shape

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_item

/-- info: 'SvelteSyntax.Pkg11Bindings01.str_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.str_self

/-- info: 'SvelteSyntax.Pkg11Bindings01.attrItem_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.attrItem_bind

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_braced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_braced

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_braced_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_braced_none

/-- info: 'SvelteSyntax.Pkg11Bindings01.endRanges_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.endRanges_iff

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_end

/-- info: 'SvelteSyntax.Pkg11Bindings01.value_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.value_unquoted

/-- info: 'SvelteSyntax.Pkg11Bindings01.cls_quote_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.cls_quote_none

/-- info: 'SvelteSyntax.Pkg11Bindings01.value_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.value_quoted

/-- info: 'SvelteSyntax.Pkg11Bindings01.attrValue_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.attrValue_unquoted

/-- info: 'SvelteSyntax.Pkg11Bindings01.attrValue_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.attrValue_quoted

/-- info: 'SvelteSyntax.Pkg11Bindings01.ItemAt.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.ItemAt.unique

/-- info: 'SvelteSyntax.Pkg11Bindings01.bind_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.bind_accepted

/-- info: 'SvelteSyntax.Pkg11Bindings01.itemAt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.itemAt_of

/-- info: 'SvelteSyntax.Pkg11Bindings01.item_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.item_unquoted

/-- info: 'SvelteSyntax.Pkg11Bindings01.item_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.item_quoted

/-- info: 'SvelteSyntax.Pkg11Bindings01.item_shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.item_shorthand

/-- info: 'SvelteSyntax.Pkg11Bindings01.exprOf_kind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.exprOf_kind

/-- info: 'SvelteSyntax.Pkg11Bindings01.bind_syntax_shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.bind_syntax_shorthand

/-- info: 'SvelteSyntax.Pkg11Bindings01.bind_syntax_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.bind_syntax_quoted

/-- info: 'SvelteSyntax.Pkg11Bindings01.litKnown_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.litKnown_sound

/-- info: 'SvelteSyntax.Pkg11Bindings01.ends_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.ends_none

/-- info: 'SvelteSyntax.Pkg11Bindings01.ends_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.ends_some

/-- info: 'SvelteSyntax.Pkg11Bindings01.starKnown_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.starKnown_sound

/-- info: 'SvelteSyntax.Pkg11Bindings01.known_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.known_sound

/-- info: 'SvelteSyntax.Pkg11Bindings01.fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.fails

/-- info: 'SvelteSyntax.Pkg11Bindings01.matches_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.matches_ref

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_startTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_startTag

/-- info: 'SvelteSyntax.Pkg11Bindings01.ws_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.ws_start

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_element

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_component

/-- info: 'SvelteSyntax.Pkg11Bindings01.parseForest_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.parseForest_of

/-- info: 'SvelteSyntax.Pkg11Bindings01.element_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.element_regular

/-- info: 'SvelteSyntax.Pkg11Bindings01.element_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.element_component

/-- info: 'SvelteSyntax.Pkg11Bindings01.tagged_selfClosing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.tagged_selfClosing

/-- info: 'SvelteSyntax.Pkg11Bindings01.known_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.known_name

/-- info: 'SvelteSyntax.Pkg11Bindings01.bind_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.bind_component

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.wsAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.wsAt_iff

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.wsRun_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.wsRun_of

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.nameAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.nameAt_iff

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.nameRun_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.nameRun_of

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.head_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.head_quoted

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.head_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.head_plain

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.head_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.head_short

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.head_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.head_input

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.braced_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.braced_quoted

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.braced_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.braced_plain

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.braced_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.braced_input

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.end_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.end_plain

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.split_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.split_name

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.agrees_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.agrees_of

/-- info: 'SvelteSyntax.Pkg11Bindings01.Examples.ext_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.Examples.ext_agrees

/-- info: 'SvelteSyntax.Pkg11Bindings01.mt_not_brace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg11Bindings01.mt_not_brace
