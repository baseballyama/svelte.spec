/-
  Annex D.4 (SvelteSyntax): axiom audit of the work package 10-template-tags-01 (`Pkg10TemplateTags01*.lean`), in the
  form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the modules is listed, in file order.
-/
import SvelteSyntax.Pkg10TemplateTags01
import SvelteSyntax.Pkg10TemplateTags01Tags
import SvelteSyntax.Pkg10TemplateTags01Externals
import SvelteSyntax.Pkg10TemplateTags01Decl
import SvelteSyntax.Pkg10TemplateTags01Ast
import SvelteSyntax.Pkg10TemplateTags01Trace
import SvelteSyntax.Pkg10TemplateTags01Chains
import SvelteSyntax.Pkg10TemplateTags01Codes
import SvelteSyntax.Pkg10TemplateTags01First
import SvelteSyntax.Pkg10TemplateTags01Types
import SvelteSyntax.Pkg10TemplateTags01Strip
import SvelteSyntax.Pkg10TemplateTags01Read
import SvelteSyntax.Pkg10TemplateTags01Command
import SvelteSyntax.Pkg10TemplateTags01Reject
import SvelteSyntax.Pkg10TemplateTags01Examples
import SvelteSyntax.Pkg10TemplateTags01Stop

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.litAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.litAt_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.litStep_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.litStep_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.litStep_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.litStep_none

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.TextAt.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.TextAt.agree

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.TextAt.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.TextAt.head

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.star_cls_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.star_cls_forest

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.ws_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.ws_forest

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.toT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.toT

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.toT_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.toT_none

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.ref_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.ref_env

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.part_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.part_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.seq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.seq_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.seqOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.seqOf_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.ref_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.ref_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.production_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.production_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.noStartWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.noStartWith_sound

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.noStart_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.noStart_sound

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.tag_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.tag_fails

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.star_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.star_step

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.ref_star_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.ref_star_step

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.component_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.component_rule

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.content_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.content_rule

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.topItem_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.topItem_node

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.reads_of_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.reads_of_node

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.component_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.component_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Reached.iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Reached.iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Reached.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Reached.reads

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Reached.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Reached.accepted_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Reached.end_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Reached.end_accepted

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Reads.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Reads.accepted

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.node_rule' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.node_rule

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.special_rule' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.special_rule

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.block_rule' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.block_rule

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.node_at_brace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.node_at_brace

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.block_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.block_fails

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.named_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.named_fails

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.special_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.special_reads

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.special_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.special_ref

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.html_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.html_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.render_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.render_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.const_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.const_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.wsBrace_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.wsBrace_total

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.debug_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.debug_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Form.name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Form.name

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.TextAt.not_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.TextAt.not_hash

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.html_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.html_accepted

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.render_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.render_accepted

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.const_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.const_accepted

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.debug_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.debug_accepted

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.snippet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.snippet_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.snippetClose_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.snippetClose_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.snippet_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.snippet_block

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.snippet_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.snippet_accepted

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.cpAt_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.cpAt_lt

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.lt_size' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.lt_size

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.externalLexicalDeclaration_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.externalLexicalDeclaration_congr

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.bracketScan_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.bracketScan_le

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.tagExt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.tagExt_spec

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.hasAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.hasAt_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.declWord_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.declWord_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.declStepOne_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.declStepOne_false

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.externalLexicalDeclaration_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.externalLexicalDeclaration_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.isWs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.isWs_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.wsAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.wsAt_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.skipWs_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.skipWs_run

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.parameterList_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.parameterList_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.externalSnippetParameters_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.externalSnippetParameters_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.text_brace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.text_brace

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.text_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.text_close

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.decl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.decl_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.word_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.word_head

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.no_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.no_named

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.decl_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.decl_accepted

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.lit1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.lit1

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.reserved_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.reserved_match

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.expr_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.expr_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.ref_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.ref_result

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.choice_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.choice_next

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.not_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.not_declaration

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.not_declaration_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.not_declaration_accepted

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.decl_not_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.decl_not_expression

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.snippet_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.snippet_form

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.typeScript_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.typeScript_accepted

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.typeParameters_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.typeParameters_fail

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.pick_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.pick_first

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.node_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.node_inner

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.inner_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.inner_special

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.inner_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.inner_block

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.node_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.node_special

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.pick_skip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.pick_skip

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.node_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.node_html

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.node_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.node_render

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.node_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.node_const

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.node_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.node_decl

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.node_debug' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.node_debug

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.node_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.node_expression

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.ctx_skipWs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.ctx_skipWs

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.node_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.node_snippet

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Step.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Step.trans

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Step.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Step.congr

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Step.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Step.same

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Step.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Step.add

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.traceLStar_covers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.traceLStar_covers

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.traceLStar_look_decls' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.traceLStar_look_decls

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.failL_look_decls' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.failL_look_decls

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.traceL_look_decls' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.traceL_look_decls

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.traceL_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.traceL_covers

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.fails_path' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.fails_path

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.runL_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.runL_step

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.kept_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.kept_fails

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.stops_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.stops_pos

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.stops_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.stops_mem

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.stops_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.stops_decls

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.chain_seq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.chain_seq

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.chain_seq_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.chain_seq_none

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.chain_ref' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.chain_ref

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.chain_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.chain_star

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.chain_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.chain_trans

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.chain_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.chain_split

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.around_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.around_closed

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.frames_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.frames_reach

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.single_chain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.single_chain

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.single_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.single_fail

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.single_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.single_match

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.identifier_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.identifier_rule

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.ends_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.ends_of

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Ends.frame' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Ends.frame

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.ends_seq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.ends_seq

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.ends_ref' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.ends_ref

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.ends_star' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.ends_star

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.ends_lit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.ends_lit

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.ws_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.ws_ends

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.not_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.not_inv

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.name_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.name_ends

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.extFailPos_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.extFailPos_run

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.snippet_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.snippet_rule

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.snippet_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.snippet_ends

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.signature_failures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.signature_failures

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.backWhile_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.backWhile_run

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.tagAt_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.tagAt_none

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.signature_specific' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.signature_specific

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.signature_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.signature_default

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.findSome_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.findSome_of

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.signature_classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.signature_classify

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Before.frame' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Before.frame

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.before_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.before_of

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.chain_choice' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.chain_choice

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.before_ref' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.before_ref

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.before_choice' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.before_choice

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.before_seq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.before_seq

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.before_seq_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.before_seq_none

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.lit_fail_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.lit_fail_first

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.noStart_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.noStart_before

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.before_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.before_tag

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.before_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.before_named

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.before_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.before_lt

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.topItem_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.topItem_eq

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.lt_rules' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.lt_rules

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.not_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.not_none

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.before_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.before_item

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.text_rule' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.text_rule

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.signature_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.signature_first

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.star_last' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.star_last

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.stops_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.stops_rejected

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.retry_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.retry_code

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.containsTs_signature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.containsTs_signature

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.signature_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.signature_code

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.typeParameters_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.typeParameters_code

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Balanced.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Balanced.le

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Balanced.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Balanced.close

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.annotation_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.annotation_code

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.typeParameters_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.typeParameters_first

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.annotation_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.annotation_first

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.dropRanges_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.dropRanges_append

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.dropRanges_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.dropRanges_outside

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.dropRanges_inside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.dropRanges_inside

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.rangesAt_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.rangesAt_ge

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.dropRanges_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.dropRanges_typed

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.typed_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.typed_block

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.tagCore_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.tagCore_accepted

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.tagCore_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.tagCore_error

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.tagCore_typeParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.tagCore_typeParameters

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.tagCore_annotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.tagCore_annotation

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.snippet_item_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.snippet_item_fails

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.signature_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.signature_rejected

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.tagCore_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.tagCore_rejected

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Examples.ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Examples.ws

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Examples.at'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Examples.at'

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Examples.open_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Examples.open_of

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Examples.text_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Examples.text_of

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.noDeclCode_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.noDeclCode_of

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Reads.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Reads.ok

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.html_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.html_read

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.render_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.render_read

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.const_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.const_read

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.debug_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.debug_read

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.decl_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.decl_read

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.not_declaration_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.not_declaration_read

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.one_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.one_node

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.snippet_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.snippet_read

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.typeScript_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.typeScript_removed

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.signatureStop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.signatureStop_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.tagCore_typeParameters_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.tagCore_typeParameters_at

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.tagCore_annotation_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.tagCore_annotation_at

/-- info: 'SvelteSyntax.Pkg10TemplateTags01.Examples.runStops_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags01.Examples.runStops_sound
