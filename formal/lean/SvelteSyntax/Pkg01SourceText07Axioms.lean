/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-07: the axioms that the theorems of the package depend on. The
  build fails if a theorem depends on anything other than `propext`, `Classical.choice` and `Quot.sound`.
  Every theorem of the modules is listed, in file order.
-/
import SvelteSyntax.Pkg01SourceText07Examples

/-- info: 'SvelteSyntax.Pkg01SourceText07.star_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.star_cls

/-- info: 'SvelteSyntax.Pkg01SourceText07.Longest.congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Longest.congr

/-- info: 'SvelteSyntax.Pkg01SourceText07.Longest.unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Longest.unique

/-- info: 'SvelteSyntax.Pkg01SourceText07.ws_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.ws_table

/-- info: 'SvelteSyntax.Pkg01SourceText07.tagChar_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.tagChar_none

/-- info: 'SvelteSyntax.Pkg01SourceText07.plus_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.plus_cls

/-- info: 'SvelteSyntax.Pkg01SourceText07.name_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.name_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.quoted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.quoted_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.not_quoted_both' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.not_quoted_both

/-- info: 'SvelteSyntax.Pkg01SourceText07.Quoted.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Quoted.unique

/-- info: 'SvelteSyntax.Pkg01SourceText07.value_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.value_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.value_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.value_none

/-- info: 'SvelteSyntax.Pkg01SourceText07.no_value_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.no_value_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.ValueAt.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.ValueAt.lt

/-- info: 'SvelteSyntax.Pkg01SourceText07.ValueAt.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.ValueAt.unique

/-- info: 'SvelteSyntax.Pkg01SourceText07.NameAt.unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.NameAt.unique

/-- info: 'SvelteSyntax.Pkg01SourceText07.quote_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.quote_none

/-- info: 'SvelteSyntax.Pkg01SourceText07.attr_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.attr_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.AttrAt.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.AttrAt.lt

/-- info: 'SvelteSyntax.Pkg01SourceText07.AttrsTo.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.AttrsTo.le

/-- info: 'SvelteSyntax.Pkg01SourceText07.AttrsTo.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.AttrsTo.trans

/-- info: 'SvelteSyntax.Pkg01SourceText07.readAttrs_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.readAttrs_succ

/-- info: 'SvelteSyntax.Pkg01SourceText07.afterWs_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.afterWs_run

/-- info: 'SvelteSyntax.Pkg01SourceText07.runB_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.runB_name

/-- info: 'SvelteSyntax.Pkg01SourceText07.runB_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.runB_value

/-- info: 'SvelteSyntax.Pkg01SourceText07.readAttrs_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.readAttrs_attr

/-- info: 'SvelteSyntax.Pkg01SourceText07.readAttrs_to' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.readAttrs_to

/-- info: 'SvelteSyntax.Pkg01SourceText07.readAttrs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.readAttrs_ok

/-- info: 'SvelteSyntax.Pkg01SourceText07.okE_startE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.okE_startE

/-- info: 'SvelteSyntax.Pkg01SourceText07.okE_attrs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.okE_attrs

/-- info: 'SvelteSyntax.Pkg01SourceText07.litAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.litAt_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.opens_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.opens_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.opens_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.opens_unique

/-- info: 'SvelteSyntax.Pkg01SourceText07.startE_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.startE_eq

/-- info: 'SvelteSyntax.Pkg01SourceText07.attr_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.attr_step

/-- info: 'SvelteSyntax.Pkg01SourceText07.attrs_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.attrs_steps

/-- info: 'SvelteSyntax.Pkg01SourceText07.no_name_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.no_name_step

/-- info: 'SvelteSyntax.Pkg01SourceText07.attrs_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.attrs_end

/-- info: 'SvelteSyntax.Pkg01SourceText07.name_char' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.name_char

/-- info: 'SvelteSyntax.Pkg01SourceText07.no_name_at' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.no_name_at

/-- info: 'SvelteSyntax.Pkg01SourceText07.broken_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.broken_end

/-- info: 'SvelteSyntax.Pkg01SourceText07.broken_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.broken_read

/-- info: 'SvelteSyntax.Pkg01SourceText07.readAttrs_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.readAttrs_error

/-- info: 'SvelteSyntax.Pkg01SourceText07.start_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.start_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.tagCode_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.tagCode_head

/-- info: 'SvelteSyntax.Pkg01SourceText07.close_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.close_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.rule_script' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.rule_script

/-- info: 'SvelteSyntax.Pkg01SourceText07.env_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.env_of

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.result

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_none

/-- info: 'SvelteSyntax.Pkg01SourceText07.Opens.lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Opens.lt

/-- info: 'SvelteSyntax.Pkg01SourceText07.item_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.item_raw

/-- info: 'SvelteSyntax.Pkg01SourceText07.item_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.item_none

/-- info: 'SvelteSyntax.Pkg01SourceText07.styleEnd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.styleEnd_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.style_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.style_none

/-- info: 'SvelteSyntax.Pkg01SourceText07.no_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.no_style

/-- info: 'SvelteSyntax.Pkg01SourceText07.no_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.no_script

/-- info: 'SvelteSyntax.Pkg01SourceText07.content_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.content_style

/-- info: 'SvelteSyntax.Pkg01SourceText07.exists_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.exists_first

/-- info: 'SvelteSyntax.Pkg01SourceText07.content_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.content_script

/-- info: 'SvelteSyntax.Pkg01SourceText07.tag_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.tag_fails

/-- info: 'SvelteSyntax.Pkg01SourceText07.endOf_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.endOf_of

/-- info: 'SvelteSyntax.Pkg01SourceText07.stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.stuck

/-- info: 'SvelteSyntax.Pkg01SourceText07.rejected_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.rejected_isSome

/-- info: 'SvelteSyntax.Pkg01SourceText07.star_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.star_all

/-- info: 'SvelteSyntax.Pkg01SourceText07.cls_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.cls_part

/-- info: 'SvelteSyntax.Pkg01SourceText07.ref_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.ref_part

/-- info: 'SvelteSyntax.Pkg01SourceText07.part_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.part_star

/-- info: 'SvelteSyntax.Pkg01SourceText07.part_ref100' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.part_ref100

/-- info: 'SvelteSyntax.Pkg01SourceText07.part_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.part_cls

/-- info: 'SvelteSyntax.Pkg01SourceText07.part_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.part_end

/-- info: 'SvelteSyntax.Pkg01SourceText07.mod_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.mod_seq

/-- info: 'SvelteSyntax.Pkg01SourceText07.mod_ref' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.mod_ref

/-- info: 'SvelteSyntax.Pkg01SourceText07.parts_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.parts_end

/-- info: 'SvelteSyntax.Pkg01SourceText07.part_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.part_total

/-- info: 'SvelteSyntax.Pkg01SourceText07.total_star100' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.total_star100

/-- info: 'SvelteSyntax.Pkg01SourceText07.lit_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.lit_in

/-- info: 'SvelteSyntax.Pkg01SourceText07.expr_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.expr_none

/-- info: 'SvelteSyntax.Pkg01SourceText07.ref_env'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.ref_env'

/-- info: 'SvelteSyntax.Pkg01SourceText07.chunks_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.chunks_star

/-- info: 'SvelteSyntax.Pkg01SourceText07.open_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.open_none

/-- info: 'SvelteSyntax.Pkg01SourceText07.ws_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.ws_match

/-- info: 'SvelteSyntax.Pkg01SourceText07.eq_not_ws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.eq_not_ws

/-- info: 'SvelteSyntax.Pkg01SourceText07.name60' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.name60

/-- info: 'SvelteSyntax.Pkg01SourceText07.ws61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.ws61

/-- info: 'SvelteSyntax.Pkg01SourceText07.eq_value_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.eq_value_none

/-- info: 'SvelteSyntax.Pkg01SourceText07.valueA_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.valueA_match

/-- info: 'SvelteSyntax.Pkg01SourceText07.valueB_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.valueB_match

/-- info: 'SvelteSyntax.Pkg01SourceText07.name_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.name_rest

/-- info: 'SvelteSyntax.Pkg01SourceText07.parts_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.parts_rest

/-- info: 'SvelteSyntax.Pkg01SourceText07.open_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.open_item

/-- info: 'SvelteSyntax.Pkg01SourceText07.sourceCode_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.sourceCode_isSome

/-- info: 'SvelteSyntax.Pkg01SourceText07.source_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.source_stuck

/-- info: 'SvelteSyntax.Pkg01SourceText07.source_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.source_tag

/-- info: 'SvelteSyntax.Pkg01SourceText07.startTag_rule' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.startTag_rule

/-- info: 'SvelteSyntax.Pkg01SourceText07.items_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.items_star

/-- info: 'SvelteSyntax.Pkg01SourceText07.start_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.start_open

/-- info: 'SvelteSyntax.Pkg01SourceText07.item_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.item_progress

/-- info: 'SvelteSyntax.Pkg01SourceText07.quoteOpen_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.quoteOpen_of

/-- info: 'SvelteSyntax.Pkg01SourceText07.openValue_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.openValue_of

/-- info: 'SvelteSyntax.Pkg01SourceText07.itemOpen_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.itemOpen_of

/-- info: 'SvelteSyntax.Pkg01SourceText07.options_cut_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.options_cut_code

/-- info: 'SvelteSyntax.Pkg01SourceText07.options_open_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.options_open_code

/-- info: 'SvelteSyntax.Pkg01SourceText07.OptionsOpen.get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.OptionsOpen.get

/-- info: 'SvelteSyntax.Pkg01SourceText07.OptionsOpen.lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.OptionsOpen.lt

/-- info: 'SvelteSyntax.Pkg01SourceText07.options_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.options_none

/-- info: 'SvelteSyntax.Pkg01SourceText07.codeAt_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.codeAt_options

/-- info: 'SvelteSyntax.Pkg01SourceText07.source_options_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.source_options_cut

/-- info: 'SvelteSyntax.Pkg01SourceText07.source_options_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.source_options_open

/-- info: 'SvelteSyntax.Pkg01SourceText07.toRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.toRun

/-- info: 'SvelteSyntax.Pkg01SourceText07.toRunNone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.toRunNone

/-- info: 'SvelteSyntax.Pkg01SourceText07.str_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.str_empty

/-- info: 'SvelteSyntax.Pkg01SourceText07.value_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.value_text

/-- info: 'SvelteSyntax.Pkg01SourceText07.staticAttr_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.staticAttr_one

/-- info: 'SvelteSyntax.Pkg01SourceText07.staticAttr_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.staticAttr_two

/-- info: 'SvelteSyntax.Pkg01SourceText07.attr_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.attr_tree

/-- info: 'SvelteSyntax.Pkg01SourceText07.AttrText.attr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.AttrText.attr

/-- info: 'SvelteSyntax.Pkg01SourceText07.AttrsRead.attrs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.AttrsRead.attrs

/-- info: 'SvelteSyntax.Pkg01SourceText07.attrs_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.attrs_tree

/-- info: 'SvelteSyntax.Pkg01SourceText07.picks_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.picks_filterMap

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_eq

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_tree

/-- info: 'SvelteSyntax.Pkg01SourceText07.mem_picks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.mem_picks

/-- info: 'SvelteSyntax.Pkg01SourceText07.component_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.component_items

/-- info: 'SvelteSyntax.Pkg01SourceText07.item_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.item_at

/-- info: 'SvelteSyntax.Pkg01SourceText07.bounded_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.bounded_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.bounded_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.bounded_other

/-- info: 'SvelteSyntax.Pkg01SourceText07.bounded_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.bounded_sound

/-- info: 'SvelteSyntax.Pkg01SourceText07.bounded_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.bounded_parts

/-- info: 'SvelteSyntax.Pkg01SourceText07.source_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.source_same

/-- info: 'SvelteSyntax.Pkg01SourceText07.runB_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.runB_none

/-- info: 'SvelteSyntax.Pkg01SourceText07.tagCode_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.tagCode_end

/-- info: 'SvelteSyntax.Pkg01SourceText07.tagCode_broken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.tagCode_broken

/-- info: 'SvelteSyntax.Pkg01SourceText07.tagCode_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.tagCode_stop

/-- info: 'SvelteSyntax.Pkg01SourceText07.tagCode_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.tagCode_content

/-- info: 'SvelteSyntax.Pkg01SourceText07.static_attribute_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.static_attribute_eof

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_eof

/-- info: 'SvelteSyntax.Pkg01SourceText07.style_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.style_eof

/-- info: 'SvelteSyntax.Pkg01SourceText07.static_missing_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.static_missing_value

/-- info: 'SvelteSyntax.Pkg01SourceText07.missing_value_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.missing_value_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.static_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.static_quote

/-- info: 'SvelteSyntax.Pkg01SourceText07.static_space_before_equals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.static_space_before_equals

/-- info: 'SvelteSyntax.Pkg01SourceText07.self_closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.self_closing

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_self_closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_self_closing

/-- info: 'SvelteSyntax.Pkg01SourceText07.style_self_closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.style_self_closing

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_unclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_unclosed

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_js_parse_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_js_parse_error

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_accepted

/-- info: 'SvelteSyntax.Pkg01SourceText07.content_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.content_css

/-- info: 'SvelteSyntax.Pkg01SourceText07.style_unclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.style_unclosed

/-- info: 'SvelteSyntax.Pkg01SourceText07.style_invalid_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.style_invalid_content

/-- info: 'SvelteSyntax.Pkg01SourceText07.options_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.options_eof

/-- info: 'SvelteSyntax.Pkg01SourceText07.options_unclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.options_unclosed

/-- info: 'SvelteSyntax.Pkg01SourceText07.options_other_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.options_other_end

/-- info: 'SvelteSyntax.Pkg01SourceText07.source_options_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.source_options_end

/-- info: 'SvelteSyntax.Pkg01SourceText07.options_end_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.options_end_code

/-- info: 'SvelteSyntax.Pkg01SourceText07.start_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.start_style

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_source

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_here

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_end_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_end_inside

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_module_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_module_iff

/-- info: 'SvelteSyntax.Pkg01SourceText07.script_export_undeclared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.script_export_undeclared

/-- info: 'SvelteSyntax.Pkg01SourceText07.decoded_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.decoded_plain

/-- info: 'SvelteSyntax.Pkg01SourceText07.static_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.static_text

/-- info: 'SvelteSyntax.Pkg01SourceText07.value_mismatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.value_mismatched

/-- info: 'SvelteSyntax.Pkg01SourceText07.AttrAt.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.AttrAt.unique

/-- info: 'SvelteSyntax.Pkg01SourceText07.attr_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.attr_mem

/-- info: 'SvelteSyntax.Pkg01SourceText07.static_value_mismatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.static_value_mismatched

/-- info: 'SvelteSyntax.Pkg01SourceText07.node_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.node_here

/-- info: 'SvelteSyntax.Pkg01SourceText07.form_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.form_ne

/-- info: 'SvelteSyntax.Pkg01SourceText07.opens_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.opens_tag

/-- info: 'SvelteSyntax.Pkg01SourceText07.case_sensitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.case_sensitive

/-- info: 'SvelteSyntax.Pkg01SourceText07.style_end_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.style_end_tag

/-- info: 'SvelteSyntax.Pkg01SourceText07.style_end_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.style_end_text

/-- info: 'SvelteSyntax.Pkg01SourceText07.style_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.style_here

/-- info: 'SvelteSyntax.Pkg01SourceText07.Examples.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Examples.sound

/-- info: 'SvelteSyntax.Pkg01SourceText07.Examples.matchOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Examples.matchOf

/-- info: 'SvelteSyntax.Pkg01SourceText07.Examples.optionsStop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Examples.optionsStop

/-- info: 'SvelteSyntax.Pkg01SourceText07.Examples.space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Examples.space

/-- info: 'SvelteSyntax.Pkg01SourceText07.Examples.attrOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Examples.attrOf

/-- info: 'SvelteSyntax.Pkg01SourceText07.Examples.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Examples.same

/-- info: 'SvelteSyntax.Pkg01SourceText07.Examples.headOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Examples.headOf

/-- info: 'SvelteSyntax.Pkg01SourceText07.Examples.itemOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Examples.itemOf

/-- info: 'SvelteSyntax.Pkg01SourceText07.Examples.nameOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Examples.nameOf

/-- info: 'SvelteSyntax.Pkg01SourceText07.Examples.valueOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Examples.valueOf

/-- info: 'SvelteSyntax.Pkg01SourceText07.Examples.firstOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Examples.firstOf

/-- info: 'SvelteSyntax.Pkg01SourceText07.Examples.construct_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Examples.construct_of

/-- info: 'SvelteSyntax.Pkg01SourceText07.Examples.mismatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText07.Examples.mismatched
