/-
  Annex D.4 (SvelteSyntax): axiom audit of the work package 02-markup-01 (`Pkg02Markup01*.lean`), in
  the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the modules is listed, in file order.
-/
import SvelteSyntax.Pkg02Markup01Examples

/-- info: 'SvelteSyntax.Pkg02Markup01.afterAnd_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.afterAnd_eq

/-- info: 'SvelteSyntax.Pkg02Markup01.afterRef_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.afterRef_eq

/-- info: 'SvelteSyntax.Pkg02Markup01.lastOf_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.lastOf_append

/-- info: 'SvelteSyntax.Pkg02Markup01.lastOf_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.lastOf_iff

/-- info: 'SvelteSyntax.Pkg02Markup01.MatchE.toMatch' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.MatchE.toMatch

/-- info: 'SvelteSyntax.Pkg02Markup01.Match.toMatchE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Match.toMatchE

/-- info: 'SvelteSyntax.Pkg02Markup01.Path.toChain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Path.toChain

/-- info: 'SvelteSyntax.Pkg02Markup01.Path.ofChain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Path.ofChain

/-- info: 'SvelteSyntax.Pkg02Markup01.Path.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Path.trans

/-- info: 'SvelteSyntax.Pkg02Markup01.traceLStar_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.traceLStar_state

/-- info: 'SvelteSyntax.Pkg02Markup01.traceL_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.traceL_state

/-- info: 'SvelteSyntax.Pkg02Markup01.Step.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Step.trans

/-- info: 'SvelteSyntax.Pkg02Markup01.Step.congr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Step.congr

/-- info: 'SvelteSyntax.Pkg02Markup01.Step.same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Step.same

/-- info: 'SvelteSyntax.Pkg02Markup01.Step.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Step.add

/-- info: 'SvelteSyntax.Pkg02Markup01.pathFails_term' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.pathFails_term

/-- info: 'SvelteSyntax.Pkg02Markup01.pathFails_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.pathFails_ok

/-- info: 'SvelteSyntax.Pkg02Markup01.traceLStar_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.traceLStar_step

/-- info: 'SvelteSyntax.Pkg02Markup01.traceLStar_look_decls' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.traceLStar_look_decls

/-- info: 'SvelteSyntax.Pkg02Markup01.failL_look_decls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.failL_look_decls

/-- info: 'SvelteSyntax.Pkg02Markup01.traceL_look_decls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.traceL_look_decls

/-- info: 'SvelteSyntax.Pkg02Markup01.traceL_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.traceL_step

/-- info: 'SvelteSyntax.Pkg02Markup01.runL_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.runL_step

/-- info: 'SvelteSyntax.Pkg02Markup01.farthest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.farthest_eq

/-- info: 'SvelteSyntax.Pkg02Markup01.mem_fails_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.mem_fails_iff

/-- info: 'SvelteSyntax.Pkg02Markup01.Fails.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Fails.le

/-- info: 'SvelteSyntax.Pkg02Markup01.stops_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.stops_end

/-- info: 'SvelteSyntax.Pkg02Markup01.litKnown_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.litKnown_sound

/-- info: 'SvelteSyntax.Pkg02Markup01.evalKnown_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.evalKnown_sound

/-- info: 'SvelteSyntax.Pkg02Markup01.fails_of_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.fails_of_text

/-- info: 'SvelteSyntax.Pkg02Markup01.fails_of_text_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.fails_of_text_ext

/-- info: 'SvelteSyntax.Pkg02Markup01.fails_of_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.fails_of_end

/-- info: 'SvelteSyntax.Pkg02Markup01.text_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.text_one

/-- info: 'SvelteSyntax.Pkg02Markup01.text_two' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.text_two

/-- info: 'SvelteSyntax.Pkg02Markup01.Reaches.step' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Reaches.step

/-- info: 'SvelteSyntax.Pkg02Markup01.Reaches.call' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Reaches.call

/-- info: 'SvelteSyntax.Pkg02Markup01.Reaches.fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Reaches.fails

/-- info: 'SvelteSyntax.Pkg02Markup01.Reaches.next' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Reaches.next

/-- info: 'SvelteSyntax.Pkg02Markup01.Reaches.first' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Reaches.first

/-- info: 'SvelteSyntax.Pkg02Markup01.Reaches.left' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Reaches.left

/-- info: 'SvelteSyntax.Pkg02Markup01.Reaches.right' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Reaches.right

/-- info: 'SvelteSyntax.Pkg02Markup01.Reaches.starEnd' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Reaches.starEnd

/-- info: 'SvelteSyntax.Pkg02Markup01.styleNTs_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.styleNTs_closed

/-- info: 'SvelteSyntax.Pkg02Markup01.Path.style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Path.style

/-- info: 'SvelteSyntax.Pkg02Markup01.Reaches.notStyle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Reaches.notStyle

/-- info: 'SvelteSyntax.Pkg02Markup01.fails_end_of_match' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.fails_end_of_match

/-- info: 'SvelteSyntax.Pkg02Markup01.rejected_of_stops' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rejected_of_stops

/-- info: 'SvelteSyntax.Pkg02Markup01.Before.of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Before.of_le

/-- info: 'SvelteSyntax.Pkg02Markup01.withRetry_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.withRetry_none

/-- info: 'SvelteSyntax.Pkg02Markup01.withRetry_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.withRetry_other

/-- info: 'SvelteSyntax.Pkg02Markup01.withRetry_js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.withRetry_js

/-- info: 'SvelteSyntax.Pkg02Markup01.withRetry_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.withRetry_rejected

/-- info: 'SvelteSyntax.Pkg02Markup01.commentOpen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.commentOpen_iff

/-- info: 'SvelteSyntax.Pkg02Markup01.declCode_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.declCode_none

/-- info: 'SvelteSyntax.Pkg02Markup01.findSome_rules' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.findSome_rules

/-- info: 'SvelteSyntax.Pkg02Markup01.code_of_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.code_of_rule

/-- info: 'SvelteSyntax.Pkg02Markup01.syntaxCode_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.syntaxCode_none_iff

/-- info: 'SvelteSyntax.Pkg02Markup01.hasAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.hasAt_eq

/-- info: 'SvelteSyntax.Pkg02Markup01.cpAt_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.cpAt_some

/-- info: 'SvelteSyntax.Pkg02Markup01.cpAt_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.cpAt_eq

/-- info: 'SvelteSyntax.Pkg02Markup01.cpAt_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.cpAt_end

/-- info: 'SvelteSyntax.Pkg02Markup01.match_lit' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.match_lit

/-- info: 'SvelteSyntax.Pkg02Markup01.match_lit_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.match_lit_none

/-- info: 'SvelteSyntax.Pkg02Markup01.litAt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.litAt_one

/-- info: 'SvelteSyntax.Pkg02Markup01.match_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.match_one

/-- info: 'SvelteSyntax.Pkg02Markup01.match_one_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.match_one_none

/-- info: 'SvelteSyntax.Pkg02Markup01.litK_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.litK_zero

/-- info: 'SvelteSyntax.Pkg02Markup01.litK_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.litK_one

/-- info: 'SvelteSyntax.Pkg02Markup01.litStep_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.litStep_none

/-- info: 'SvelteSyntax.Pkg02Markup01.Reaches.litFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Reaches.litFails

/-- info: 'SvelteSyntax.Pkg02Markup01.isWs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.isWs_iff

/-- info: 'SvelteSyntax.Pkg02Markup01.wsAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.wsAt_iff

/-- info: 'SvelteSyntax.Pkg02Markup01.afterWs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.afterWs_eq

/-- info: 'SvelteSyntax.Pkg02Markup01.match_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.match_ws

/-- info: 'SvelteSyntax.Pkg02Markup01.Reaches.wsFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Reaches.wsFails

/-- info: 'SvelteSyntax.Pkg02Markup01.wsRun_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.wsRun_empty

/-- info: 'SvelteSyntax.Pkg02Markup01.tagAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.tagAt_eq

/-- info: 'SvelteSyntax.Pkg02Markup01.noCap_env' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.noCap_env

/-- info: 'SvelteSyntax.Pkg02Markup01.subs_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.subs_self

/-- info: 'SvelteSyntax.Pkg02Markup01.Path.shape' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Path.shape

/-- info: 'SvelteSyntax.Pkg02Markup01.Reaches.shape' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Reaches.shape

/-- info: 'SvelteSyntax.Pkg02Markup01.OneError.rej' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.OneError.rej

/-- info: 'SvelteSyntax.Pkg02Markup01.code_of_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.code_of_failure

/-- info: 'SvelteSyntax.Pkg02Markup01.until_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.until_match

/-- info: 'SvelteSyntax.Pkg02Markup01.lit_dec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.lit_dec

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_comment' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_comment

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_node' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_node

/-- info: 'SvelteSyntax.Pkg02Markup01.text_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.text_bound

/-- info: 'SvelteSyntax.Pkg02Markup01.comment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.comment_iff

/-- info: 'SvelteSyntax.Pkg02Markup01.Reaches.comment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Reaches.comment

/-- info: 'SvelteSyntax.Pkg02Markup01.comment_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.comment_fails

/-- info: 'SvelteSyntax.Pkg02Markup01.comment_unterminated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.comment_unterminated

/-- info: 'SvelteSyntax.Pkg02Markup01.comment_at_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.comment_at_end

/-- info: 'SvelteSyntax.Pkg02Markup01.ends_in_start_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ends_in_start_tag

/-- info: 'SvelteSyntax.Pkg02Markup01.startTag_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.startTag_ends

/-- info: 'SvelteSyntax.Pkg02Markup01.ends_after_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ends_after_lt

/-- info: 'SvelteSyntax.Pkg02Markup01.ends_in_textarea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ends_in_textarea

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_textarea' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_textarea

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_valueExpression' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_valueExpression

/-- info: 'SvelteSyntax.Pkg02Markup01.textarea_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.textarea_ends

/-- info: 'SvelteSyntax.Pkg02Markup01.startTag_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.startTag_shape

/-- info: 'SvelteSyntax.Pkg02Markup01.startTag_end_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.startTag_end_missing

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_item' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_item

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_tagComment' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_tagComment

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_attribute' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_attribute

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_shorthand' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_shorthand

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_value' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_value

/-- info: 'SvelteSyntax.Pkg02Markup01.slash_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.slash_item

/-- info: 'SvelteSyntax.Pkg02Markup01.slash_ends_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.slash_ends_nothing

/-- info: 'SvelteSyntax.Pkg02Markup01.slash_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.slash_space

/-- info: 'SvelteSyntax.Pkg02Markup01.quote_not_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.quote_not_attribute

/-- info: 'SvelteSyntax.Pkg02Markup01.quote_without_equals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.quote_without_equals

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_identifier' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_identifier

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_identifierStart' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_identifierStart

/-- info: 'SvelteSyntax.Pkg02Markup01.identifier_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.identifier_none

/-- info: 'SvelteSyntax.Pkg02Markup01.empty_shorthand_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.empty_shorthand_none

/-- info: 'SvelteSyntax.Pkg02Markup01.empty_shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.empty_shorthand

/-- info: 'SvelteSyntax.Pkg02Markup01.reserved_shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.reserved_shorthand

/-- info: 'SvelteSyntax.Pkg02Markup01.shorthand_brace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.shorthand_brace

/-- info: 'SvelteSyntax.Pkg02Markup01.empty_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.empty_value

/-- info: 'SvelteSyntax.Pkg02Markup01.chunk_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.chunk_placement

/-- info: 'SvelteSyntax.Pkg02Markup01.textarea_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.textarea_block

/-- info: 'SvelteSyntax.Pkg02Markup01.value_chunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.value_chunk

/-- info: 'SvelteSyntax.Pkg02Markup01.value_chunk_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.value_chunk_unquoted

/-- info: 'SvelteSyntax.Pkg02Markup01.value_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.value_eof

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_tag' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_tag

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_spread' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_spread

/-- info: 'SvelteSyntax.Pkg02Markup01.atExpression_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.atExpression_tag

/-- info: 'SvelteSyntax.Pkg02Markup01.atExpression_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.atExpression_value

/-- info: 'SvelteSyntax.Pkg02Markup01.atExpression_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.atExpression_spread

/-- info: 'SvelteSyntax.Pkg02Markup01.brace_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.brace_shape

/-- info: 'SvelteSyntax.Pkg02Markup01.brace_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.brace_missing

/-- info: 'SvelteSyntax.Pkg02Markup01.extFailPos_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.extFailPos_eq

/-- info: 'SvelteSyntax.Pkg02Markup01.expression_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.expression_error

/-- info: 'SvelteSyntax.Pkg02Markup01.expressionTag_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.expressionTag_none

/-- info: 'SvelteSyntax.Pkg02Markup01.empty_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.empty_tag

/-- info: 'SvelteSyntax.Pkg02Markup01.empty_tag_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.empty_tag_node

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_reserved' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_reserved

/-- info: 'SvelteSyntax.Pkg02Markup01.reservedStart_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.reservedStart_match

/-- info: 'SvelteSyntax.Pkg02Markup01.reserved_not_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.reserved_not_expression

/-- info: 'SvelteSyntax.Pkg02Markup01.reserved_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.reserved_node

/-- info: 'SvelteSyntax.Pkg02Markup01.block_tag_in_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.block_tag_in_element

/-- info: 'SvelteSyntax.Pkg02Markup01.closes_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.closes_at

/-- info: 'SvelteSyntax.Pkg02Markup01.node_at_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.node_at_end

/-- info: 'SvelteSyntax.Pkg02Markup01.element_unclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.element_unclosed

/-- info: 'SvelteSyntax.Pkg02Markup01.block_unclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.block_unclosed

/-- info: 'SvelteSyntax.Pkg02Markup01.empty_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.empty_name

/-- info: 'SvelteSyntax.Pkg02Markup01.litAt_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.litAt_append

/-- info: 'SvelteSyntax.Pkg02Markup01.raw_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.raw_shape

/-- info: 'SvelteSyntax.Pkg02Markup01.raw_unterminated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.raw_unterminated

/-- info: 'SvelteSyntax.Pkg02Markup01.endTag_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.endTag_code

/-- info: 'SvelteSyntax.Pkg02Markup01.StopsInEndTag.at' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.StopsInEndTag.at

/-- info: 'SvelteSyntax.Pkg02Markup01.endTag_code_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.endTag_code_any

/-- info: 'SvelteSyntax.Pkg02Markup01.endTag_unfinished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.endTag_unfinished

/-- info: 'SvelteSyntax.Pkg02Markup01.endTag_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.endTag_eof

/-- info: 'SvelteSyntax.Pkg02Markup01.endTag_void' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.endTag_void

/-- info: 'SvelteSyntax.Pkg02Markup01.endTag_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.endTag_error

/-- info: 'SvelteSyntax.Pkg02Markup01.endTag_autoclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.endTag_autoclosed

/-- info: 'SvelteSyntax.Pkg02Markup01.endTag_at_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.endTag_at_node

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_endTag' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_endTag

/-- info: 'SvelteSyntax.Pkg02Markup01.endTag_at_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.endTag_at_element

/-- info: 'SvelteSyntax.Pkg02Markup01.rule_mismatched' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.rule_mismatched

/-- info: 'SvelteSyntax.Pkg02Markup01.endTag_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.endTag_step

/-- info: 'SvelteSyntax.Pkg02Markup01.code_is_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.code_is_error

/-- info: 'SvelteSyntax.Pkg02Markup01.code_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.code_unique

/-- info: 'SvelteSyntax.Pkg02Markup01.before_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.before_end

/-- info: 'SvelteSyntax.Pkg02Markup01.before_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.before_mid

/-- info: 'SvelteSyntax.Pkg02Markup01.textareaEnd_eof' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.textareaEnd_eof

/-- info: 'SvelteSyntax.Pkg02Markup01.startTagEnd_eof' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.startTagEnd_eof

/-- info: 'SvelteSyntax.Pkg02Markup01.quoted_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.quoted_eof

/-- info: 'SvelteSyntax.Pkg02Markup01.Path.inside' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Path.inside

/-- info: 'SvelteSyntax.Pkg02Markup01.Path.length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Path.length

/-- info: 'SvelteSyntax.Pkg02Markup01.Path.shape_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Path.shape_here

/-- info: 'SvelteSyntax.Pkg02Markup01.Path.env_here' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Path.env_here

/-- info: 'SvelteSyntax.Pkg02Markup01.lit_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.lit_lt

/-- info: 'SvelteSyntax.Pkg02Markup01.path_alts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.path_alts

/-- info: 'SvelteSyntax.Pkg02Markup01.tag_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.tag_name

/-- info: 'SvelteSyntax.Pkg02Markup01.star_end' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.star_end

/-- info: 'SvelteSyntax.Pkg02Markup01.nameEnd_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.nameEnd_match

/-- info: 'SvelteSyntax.Pkg02Markup01.alts_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.alts_check

/-- info: 'SvelteSyntax.Pkg02Markup01.slice_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.slice_text

/-- info: 'SvelteSyntax.Pkg02Markup01.slice_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.slice_length

/-- info: 'SvelteSyntax.Pkg02Markup01.litAt_of_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.litAt_of_text

/-- info: 'SvelteSyntax.Pkg02Markup01.name_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.name_le

/-- info: 'SvelteSyntax.Pkg02Markup01.voidChoice_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.voidChoice_check

/-- info: 'SvelteSyntax.Pkg02Markup01.voidDoctype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.voidDoctype

/-- info: 'SvelteSyntax.Pkg02Markup01.excluded_void' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.excluded_void

/-- info: 'SvelteSyntax.Pkg02Markup01.endTag_name_not_void' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.endTag_name_not_void

/-- info: 'SvelteSyntax.Pkg02Markup01.path_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.path_le

/-- info: 'SvelteSyntax.Pkg02Markup01.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.check_sound

/-- info: 'SvelteSyntax.Pkg02Markup01.Place.go_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.Place.go_sound

/-- info: 'SvelteSyntax.Pkg02Markup01.walk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.walk_sound

/-- info: 'SvelteSyntax.Pkg02Markup01.answers_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.answers_sound

/-- info: 'SvelteSyntax.Pkg02Markup01.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.reached

/-- info: 'SvelteSyntax.Pkg02Markup01.wsRun_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.wsRun_check

/-- info: 'SvelteSyntax.Pkg02Markup01.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.matched

/-- info: 'SvelteSyntax.Pkg02Markup01.checkEnd_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.checkEnd_sound

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_comment

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_comment_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_comment_end

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_lt

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_startTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_startTag

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_value

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_value_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_value_unquoted

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_textarea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_textarea

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_startTag_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_startTag_end

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_slash

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_quote

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_empty_shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_empty_shorthand

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_asciiStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_asciiStart

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_reserved_shorthand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_reserved_shorthand

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_shorthand_brace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_shorthand_brace

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_empty_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_empty_value

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_value_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_value_block

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_value_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_value_tag

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_textarea_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_textarea_block

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_brace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_brace

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_runs_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_runs_on

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_empty_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_empty_tag

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_empty_value_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_empty_value_expression

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_spread

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_reserved

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_block_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_block_close

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_unclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_unclosed

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_block_unclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_block_unclosed

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_empty_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_empty_name

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_raw

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_endTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_endTag

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_endTag_void' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_endTag_void

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_endTag_unfinished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_endTag_unfinished

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_endTag_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_endTag_eof

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_endTag_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_endTag_name

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_unique

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_autoclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_autoclosed

/-- info: 'SvelteSyntax.Pkg02Markup01.markupSyntaxCode_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.markupSyntaxCode_other

/-- info: 'SvelteSyntax.Pkg02Markup01.markupSyntaxCode_no_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.markupSyntaxCode_no_slash

/-- info: 'SvelteSyntax.Pkg02Markup01.slashValue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.slashValue_iff

/-- info: 'SvelteSyntax.Pkg02Markup01.expression_runs_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.expression_runs_on

/-- info: 'SvelteSyntax.Pkg02Markup01.value_self_closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.value_self_closing

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_self_closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_self_closing

/-- info: 'SvelteSyntax.Pkg02Markup01.ex_runs_on_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup01.ex_runs_on_tag
