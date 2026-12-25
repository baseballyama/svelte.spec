/-
  Annex D.4 (SvelteSyntax), work package 17-styling-02: axiom audit (sec-annex-d-lean-checking).
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file
  order.
-/
import SvelteSyntax.Pkg17Styling02
import SvelteSyntax.Pkg17Styling02Command
import SvelteSyntax.Pkg17Styling02Selectors
import SvelteSyntax.Pkg17Styling02Steps
import SvelteSyntax.Pkg17Styling02Places
import SvelteSyntax.Pkg17Styling02Codes
import SvelteSyntax.Pkg17Styling02Examples

/-- info: 'SvelteSyntax.Pkg17Styling02.runB_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.runB_eq

/-- info: 'SvelteSyntax.Pkg17Styling02.next_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.next_congr

/-- info: 'SvelteSyntax.Pkg17Styling02.follow_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.follow_run

/-- info: 'SvelteSyntax.Pkg17Styling02.ws_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.ws_skip

/-- info: 'SvelteSyntax.Pkg17Styling02.sep_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.sep_some

/-- info: 'SvelteSyntax.Pkg17Styling02.sep_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.sep_skip

/-- info: 'SvelteSyntax.Pkg17Styling02.prop_skip140' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.prop_skip140

/-- info: 'SvelteSyntax.Pkg17Styling02.simple_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.simple_eq

/-- info: 'SvelteSyntax.Pkg17Styling02.comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.comp_eq

/-- info: 'SvelteSyntax.Pkg17Styling02.step_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.step_eq

/-- info: 'SvelteSyntax.Pkg17Styling02.list_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.list_eq

/-- info: 'SvelteSyntax.Pkg17Styling02.lead_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.lead_eq

/-- info: 'SvelteSyntax.Pkg17Styling02.okStar' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.okStar

/-- info: 'SvelteSyntax.Pkg17Styling02.cplx_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.cplx_eq

/-- info: 'SvelteSyntax.Pkg17Styling02.compRest_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.compRest_some

/-- info: 'SvelteSyntax.Pkg17Styling02.compRest_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.compRest_none

/-- info: 'SvelteSyntax.Pkg17Styling02.cplxRest_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.cplxRest_some

/-- info: 'SvelteSyntax.Pkg17Styling02.cplxRest_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.cplxRest_none

/-- info: 'SvelteSyntax.Pkg17Styling02.sep_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.sep_idem

/-- info: 'SvelteSyntax.Pkg17Styling02.term_ne' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.term_ne

/-- info: 'SvelteSyntax.Pkg17Styling02.listRest_comma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.listRest_comma

/-- info: 'SvelteSyntax.Pkg17Styling02.listRest_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.listRest_other

/-- info: 'SvelteSyntax.Pkg17Styling02.listFrom_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.listFrom_lead

/-- info: 'SvelteSyntax.Pkg17Styling02.listFrom_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.listFrom_simple

/-- info: 'SvelteSyntax.Pkg17Styling02.list_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.list_none

/-- info: 'SvelteSyntax.Pkg17Styling02.args_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.args_eq

/-- info: 'SvelteSyntax.Pkg17Styling02.fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.fwd

/-- info: 'SvelteSyntax.Pkg17Styling02.simpleAt_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.simpleAt_fwd

/-- info: 'SvelteSyntax.Pkg17Styling02.leadAt_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.leadAt_fwd

/-- info: 'SvelteSyntax.Pkg17Styling02.skip_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.skip_le

/-- info: 'SvelteSyntax.Pkg17Styling02.openComment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.openComment_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.nth_none'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.nth_none'

/-- info: 'SvelteSyntax.Pkg17Styling02.simpleAt_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.simpleAt_none

/-- info: 'SvelteSyntax.Pkg17Styling02.simpleAt_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.simpleAt_end

/-- info: 'SvelteSyntax.Pkg17Styling02.leadAt_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.leadAt_none

/-- info: 'SvelteSyntax.Pkg17Styling02.sep_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.sep_self

/-- info: 'SvelteSyntax.Pkg17Styling02.comb_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.comb_not

/-- info: 'SvelteSyntax.Pkg17Styling02.after_paren' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.after_paren

/-- info: 'SvelteSyntax.Pkg17Styling02.value_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.value_end

/-- info: 'SvelteSyntax.Pkg17Styling02.declEnd_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.declEnd_none

/-- info: 'SvelteSyntax.Pkg17Styling02.declEnd_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.declEnd_some

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_sheet

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_item

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_atRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_atRule

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_rule

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_block

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_rest

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_blockItem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_blockItem

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_afterValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_afterValue

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_declaration

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_value

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_complex

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_lead

/-- info: 'SvelteSyntax.Pkg17Styling02.flags_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.flags_stuck

/-- info: 'SvelteSyntax.Pkg17Styling02.matcher_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.matcher_first

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_attribute

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_flags

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_arguments

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_identifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_identifier

/-- info: 'SvelteSyntax.Pkg17Styling02.pseudo_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.pseudo_simple

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_simple

/-- info: 'SvelteSyntax.Pkg17Styling02.compRest_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.compRest_over

/-- info: 'SvelteSyntax.Pkg17Styling02.agree_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.agree_after

/-- info: 'SvelteSyntax.Pkg17Styling02.next_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.next_agrees

/-- info: 'SvelteSyntax.Pkg17Styling02.rank_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.rank_lt

/-- info: 'SvelteSyntax.Pkg17Styling02.nt_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.nt_fwd

/-- info: 'SvelteSyntax.Pkg17Styling02.next_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.next_lt

/-- info: 'SvelteSyntax.Pkg17Styling02.follow_enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.follow_enough

/-- info: 'SvelteSyntax.Pkg17Styling02.cssStop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.cssStop_eq

/-- info: 'SvelteSyntax.Pkg17Styling02.stopAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.stopAt_eq

/-- info: 'SvelteSyntax.Pkg17Styling02.stopAt_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.stopAt_none_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.skip_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.skip_of

/-- info: 'SvelteSyntax.Pkg17Styling02.commentOpen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.commentOpen_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.optColon_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.optColon_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.valueStart_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.valueStart_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.pseudoName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.pseudoName_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.combTo_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.combTo_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.over_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.over_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.reads_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.reads_pre

/-- info: 'SvelteSyntax.Pkg17Styling02.at_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.at_pre

/-- info: 'SvelteSyntax.Pkg17Styling02.typeRequired_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.typeRequired_simple

/-- info: 'SvelteSyntax.Pkg17Styling02.next_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.next_reads

/-- info: 'SvelteSyntax.Pkg17Styling02.simpleAt_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.simpleAt_only

/-- info: 'SvelteSyntax.Pkg17Styling02.afterValue_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.afterValue_go

/-- info: 'SvelteSyntax.Pkg17Styling02.reads_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.reads_next

/-- info: 'SvelteSyntax.Pkg17Styling02.at_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.at_stop

/-- info: 'SvelteSyntax.Pkg17Styling02.stop_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.stop_at

/-- info: 'SvelteSyntax.Pkg17Styling02.cssStop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.cssStop_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.cssStop_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.cssStop_none_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.at_end_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.at_end_none

/-- info: 'SvelteSyntax.Pkg17Styling02.not_commentOpen_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.not_commentOpen_end

/-- info: 'SvelteSyntax.Pkg17Styling02.not_listEnd_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.not_listEnd_end

/-- info: 'SvelteSyntax.Pkg17Styling02.commentOpen_not_listEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.commentOpen_not_listEnd

/-- info: 'SvelteSyntax.Pkg17Styling02.listEnd_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.listEnd_lead

/-- info: 'SvelteSyntax.Pkg17Styling02.listEnd_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.listEnd_simple

/-- info: 'SvelteSyntax.Pkg17Styling02.lead_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.lead_end

/-- info: 'SvelteSyntax.Pkg17Styling02.cssStop_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.cssStop_stops

/-- info: 'SvelteSyntax.Pkg17Styling02.cssCode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.cssCode_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.Stops.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.Stops.unique

/-- info: 'SvelteSyntax.Pkg17Styling02.expected_identifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.expected_identifier

/-- info: 'SvelteSyntax.Pkg17Styling02.identifier_place_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.identifier_place_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.identifier_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.identifier_digit

/-- info: 'SvelteSyntax.Pkg17Styling02.complex_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.complex_simple

/-- info: 'SvelteSyntax.Pkg17Styling02.empty_selector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.empty_selector

/-- info: 'SvelteSyntax.Pkg17Styling02.lead_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.lead_place

/-- info: 'SvelteSyntax.Pkg17Styling02.comb_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.comb_cases

/-- info: 'SvelteSyntax.Pkg17Styling02.trailing_combinator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.trailing_combinator

/-- info: 'SvelteSyntax.Pkg17Styling02.empty_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.empty_declaration

/-- info: 'SvelteSyntax.Pkg17Styling02.expected_token_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.expected_token_eof

/-- info: 'SvelteSyntax.Pkg17Styling02.expected_token_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.expected_token_missing

/-- info: 'SvelteSyntax.Pkg17Styling02.expected_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.expected_token

/-- info: 'SvelteSyntax.Pkg17Styling02.flags_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.flags_place

/-- info: 'SvelteSyntax.Pkg17Styling02.commentOpen_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.commentOpen_forever

/-- info: 'SvelteSyntax.Pkg17Styling02.closing_only_at_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.closing_only_at_end

/-- info: 'SvelteSyntax.Pkg17Styling02.escape_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.escape_end

/-- info: 'SvelteSyntax.Pkg17Styling02.backslash_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.backslash_last

/-- info: 'SvelteSyntax.Pkg17Styling02.name_backslash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.name_backslash

/-- info: 'SvelteSyntax.Pkg17Styling02.valueItem_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.valueItem_none

/-- info: 'SvelteSyntax.Pkg17Styling02.unexpected_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.unexpected_eof

/-- info: 'SvelteSyntax.Pkg17Styling02.value_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.value_place

/-- info: 'SvelteSyntax.Pkg17Styling02.stringOpen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.stringOpen_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.urlOpen_iff_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.urlOpen_iff_never

/-- info: 'SvelteSyntax.Pkg17Styling02.cssCode_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.cssCode_none_iff

/-- info: 'SvelteSyntax.Pkg17Styling02.cssCode_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.cssCode_cases

/-- info: 'SvelteSyntax.Pkg17Styling02.component_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.component_rejected

/-- info: 'SvelteSyntax.Pkg17Styling02.Examples.identifier_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.Examples.identifier_codes

/-- info: 'SvelteSyntax.Pkg17Styling02.Examples.trailing_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.Examples.trailing_codes

/-- info: 'SvelteSyntax.Pkg17Styling02.Examples.empty_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.Examples.empty_codes

/-- info: 'SvelteSyntax.Pkg17Styling02.Examples.token_eof_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.Examples.token_eof_codes

/-- info: 'SvelteSyntax.Pkg17Styling02.Examples.unexpected_eof_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.Examples.unexpected_eof_codes

/-- info: 'SvelteSyntax.Pkg17Styling02.Examples.token_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.Examples.token_codes

/-- info: 'SvelteSyntax.Pkg17Styling02.Examples.accepted_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.Examples.accepted_codes

/-- info: 'SvelteSyntax.Pkg17Styling02.Examples.at_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.Examples.at_digit

/-- info: 'SvelteSyntax.Pkg17Styling02.Examples.at_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.Examples.at_empty

/-- info: 'SvelteSyntax.Pkg17Styling02.Examples.component_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.Examples.component_conditions

/-- info: 'SvelteSyntax.Pkg17Styling02.Examples.string_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.Examples.string_conditions

/-- info: 'SvelteSyntax.Pkg17Styling02.compound_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.compound_inside

/-- info: 'SvelteSyntax.Pkg17Styling02.identifier_at_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.identifier_at_end

/-- info: 'SvelteSyntax.Pkg17Styling02.compound_at_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg17Styling02.compound_at_end
