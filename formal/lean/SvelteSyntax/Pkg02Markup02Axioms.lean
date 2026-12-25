/-
  Annex D.4 (SvelteSyntax): axiom audit of the work package 02-markup-02 (`Pkg02Markup02*.lean`), in
  the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the modules that is not private is listed, in file order.
-/
import SvelteSyntax.Pkg02Markup02Examples

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_append

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_amp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_amp

/-- info: 'SvelteSyntax.Pkg02Markup02.isAsciiAlnum_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.isAsciiAlnum_iff

/-- info: 'SvelteSyntax.Pkg02Markup02.name_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.name_form

/-- info: 'SvelteSyntax.Pkg02Markup02.repl_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.repl_form

/-- info: 'SvelteSyntax.Pkg02Markup02.repl_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.repl_unique

/-- info: 'SvelteSyntax.Pkg02Markup02.namedRef_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.namedRef_spec

/-- info: 'SvelteSyntax.Pkg02Markup02.namedRef_of_longest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.namedRef_of_longest

/-- info: 'SvelteSyntax.Pkg02Markup02.name_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.name_head

/-- info: 'SvelteSyntax.Pkg02Markup02.semicolon_longest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.semicolon_longest

/-- info: 'SvelteSyntax.Pkg02Markup02.replText_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.replText_named

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_named

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_legacy

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_legacy_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_legacy_always

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_legacy_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_legacy_attr

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_attr_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_attr_kept

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_attr_equals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_attr_equals

/-- info: 'SvelteSyntax.Pkg02Markup02.attr_reference_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.attr_reference_end

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_attr_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_attr_always

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_unknown_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_unknown_name

/-- info: 'SvelteSyntax.Pkg02Markup02.digitsValue_concat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.digitsValue_concat

/-- info: 'SvelteSyntax.Pkg02Markup02.digit_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.digit_values

/-- info: 'SvelteSyntax.Pkg02Markup02.numericRef_dec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.numericRef_dec

/-- info: 'SvelteSyntax.Pkg02Markup02.numericRef_hex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.numericRef_hex

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_decimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_decimal

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_hex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_hex

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_zero

/-- info: 'SvelteSyntax.Pkg02Markup02.validate_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.validate_scalar

/-- info: 'SvelteSyntax.Pkg02Markup02.digitsOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.digitsOf_spec

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_number

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_unknown_numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_unknown_numeric

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_unknown_hex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_unknown_hex

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_attr_line_feed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_attr_line_feed

/-- info: 'SvelteSyntax.Pkg02Markup02.validate_1252' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.validate_1252

/-- info: 'SvelteSyntax.Pkg02Markup02.decode_1252' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.decode_1252

/-- info: 'SvelteSyntax.Pkg02Markup02.inv_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.inv_lit

/-- info: 'SvelteSyntax.Pkg02Markup02.inv_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.inv_cls

/-- info: 'SvelteSyntax.Pkg02Markup02.inv_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.inv_any

/-- info: 'SvelteSyntax.Pkg02Markup02.inv_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.inv_ref

/-- info: 'SvelteSyntax.Pkg02Markup02.inv_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.inv_capture

/-- info: 'SvelteSyntax.Pkg02Markup02.inv_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.inv_seq

/-- info: 'SvelteSyntax.Pkg02Markup02.inv_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.inv_choice

/-- info: 'SvelteSyntax.Pkg02Markup02.inv_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.inv_plus

/-- info: 'SvelteSyntax.Pkg02Markup02.inv_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.inv_and

/-- info: 'SvelteSyntax.Pkg02Markup02.inv_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.inv_not

/-- info: 'SvelteSyntax.Pkg02Markup02.inv_seq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.inv_seq_some

/-- info: 'SvelteSyntax.Pkg02Markup02.MatchT.avoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.MatchT.avoids

/-- info: 'SvelteSyntax.Pkg02Markup02.MatchT.tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.MatchT.tree

/-- info: 'SvelteSyntax.Pkg02Markup02.rule_name' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.rule_name

/-- info: 'SvelteSyntax.Pkg02Markup02.star_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.star_name

/-- info: 'SvelteSyntax.Pkg02Markup02.name_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.name_match

/-- info: 'SvelteSyntax.Pkg02Markup02.litAt_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.litAt_get

/-- info: 'SvelteSyntax.Pkg02Markup02.slice_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.slice_get

/-- info: 'SvelteSyntax.Pkg02Markup02.slice_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.slice_lit

/-- info: 'SvelteSyntax.Pkg02Markup02.lit_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.lit_slice

/-- info: 'SvelteSyntax.Pkg02Markup02.rule_end' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.rule_end

/-- info: 'SvelteSyntax.Pkg02Markup02.rule_ws' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.rule_ws

/-- info: 'SvelteSyntax.Pkg02Markup02.nameEnds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.nameEnds_iff

/-- info: 'SvelteSyntax.Pkg02Markup02.lit1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.lit1

/-- info: 'SvelteSyntax.Pkg02Markup02.end_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.end_match

/-- info: 'SvelteSyntax.Pkg02Markup02.lits_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.lits_some

/-- info: 'SvelteSyntax.Pkg02Markup02.guard_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.guard_name

/-- info: 'SvelteSyntax.Pkg02Markup02.alts_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.alts_some

/-- info: 'SvelteSyntax.Pkg02Markup02.rule_excluded' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.rule_excluded

/-- info: 'SvelteSyntax.Pkg02Markup02.alt_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.alt_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.alt_notRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.alt_notRaw

/-- info: 'SvelteSyntax.Pkg02Markup02.nodes_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.nodes_check

/-- info: 'SvelteSyntax.Pkg02Markup02.alts_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.alts_check

/-- info: 'SvelteSyntax.Pkg02Markup02.raw_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.raw_check

/-- info: 'SvelteSyntax.Pkg02Markup02.tree_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.tree_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.lit_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.lit_some

/-- info: 'SvelteSyntax.Pkg02Markup02.lit1_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.lit1_some

/-- info: 'SvelteSyntax.Pkg02Markup02.cls_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.cls_some

/-- info: 'SvelteSyntax.Pkg02Markup02.star_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.star_cls

/-- info: 'SvelteSyntax.Pkg02Markup02.ws_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.ws_some

/-- info: 'SvelteSyntax.Pkg02Markup02.ref_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.ref_some

/-- info: 'SvelteSyntax.Pkg02Markup02.not_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.not_some

/-- info: 'SvelteSyntax.Pkg02Markup02.quoted_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.quoted_le

/-- info: 'SvelteSyntax.Pkg02Markup02.text_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.text_place

/-- info: 'SvelteSyntax.Pkg02Markup02.rule_value' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.rule_value

/-- info: 'SvelteSyntax.Pkg02Markup02.value_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.value_place

/-- info: 'SvelteSyntax.Pkg02Markup02.attribute_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.attribute_place

/-- info: 'SvelteSyntax.Pkg02Markup02.area_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.area_check

/-- info: 'SvelteSyntax.Pkg02Markup02.not_mem_label' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.not_mem_label

/-- info: 'SvelteSyntax.Pkg02Markup02.area_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.area_end

/-- info: 'SvelteSyntax.Pkg02Markup02.area_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.area_place

/-- info: 'SvelteSyntax.Pkg02Markup02.tree_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.tree_full

/-- info: 'SvelteSyntax.Pkg02Markup02.jsOf_slice' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.jsOf_slice

/-- info: 'SvelteSyntax.Pkg02Markup02.aveExpr_slice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.aveExpr_slice

/-- info: 'SvelteSyntax.Pkg02Markup02.chunksIn_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.chunksIn_runs

/-- info: 'SvelteSyntax.Pkg02Markup02.chunksIn_js' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.chunksIn_js

/-- info: 'SvelteSyntax.Pkg02Markup02.empty_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.empty_text

/-- info: 'SvelteSyntax.Pkg02Markup02.empty_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.empty_runs

/-- info: 'SvelteSyntax.Pkg02Markup02.attrValue_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.attrValue_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.picks_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.picks_nil

/-- info: 'SvelteSyntax.Pkg02Markup02.attrValue_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.attrValue_at

/-- info: 'SvelteSyntax.Pkg02Markup02.optValue_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.optValue_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.directive_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.directive_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.itemOk_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.itemOk_value

/-- info: 'SvelteSyntax.Pkg02Markup02.attrItem_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.attrItem_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.attrItem_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.attrItem_place

/-- info: 'SvelteSyntax.Pkg02Markup02.startTag_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.startTag_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.data_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.data_simple

/-- info: 'SvelteSyntax.Pkg02Markup02.specialTag_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.specialTag_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.cps_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.cps_eq

/-- info: 'SvelteSyntax.Pkg02Markup02.pick_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.pick_none

/-- info: 'SvelteSyntax.Pkg02Markup02.textareaContent_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.textareaContent_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.runs_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.runs_text

/-- info: 'SvelteSyntax.Pkg02Markup02.element_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.element_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.content_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.content_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.form_beq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.form_beq

/-- info: 'SvelteSyntax.Pkg02Markup02.pick_first' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.pick_first

/-- info: 'SvelteSyntax.Pkg02Markup02.need_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.need_first

/-- info: 'SvelteSyntax.Pkg02Markup02.need_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.need_mem

/-- info: 'SvelteSyntax.Pkg02Markup02.need_label' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.need_label

/-- info: 'SvelteSyntax.Pkg02Markup02.empty_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.empty_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.area_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.area_of

/-- info: 'SvelteSyntax.Pkg02Markup02.tagged_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.tagged_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.simple_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.simple_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.element_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.element_good

/-- info: 'SvelteSyntax.Pkg02Markup02.good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.good

/-- info: 'SvelteSyntax.Pkg02Markup02.component_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.component_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.occurs_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.occurs_data

/-- info: 'SvelteSyntax.Pkg02Markup02.construct_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.construct_good

/-- info: 'SvelteSyntax.Pkg02Markup02.text_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.text_decoded

/-- info: 'SvelteSyntax.Pkg02Markup02.no_other_decoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.no_other_decoding

/-- info: 'SvelteSyntax.Pkg02Markup02.textarea_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.textarea_decoded

/-- info: 'SvelteSyntax.Pkg02Markup02.attribute_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.attribute_decoded

/-- info: 'SvelteSyntax.Pkg02Markup02.attribute_place_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.attribute_place_ok

/-- info: 'SvelteSyntax.Pkg02Markup02.textOnly_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.textOnly_value

/-- info: 'SvelteSyntax.Pkg02Markup02.someRefs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup02.someRefs_ok
