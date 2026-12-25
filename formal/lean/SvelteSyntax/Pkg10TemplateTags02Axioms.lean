/-
  Annex D.4 (SvelteSyntax): axiom audit of the work package 10-template-tags-02 (`Pkg10TemplateTags02*.lean`), in the
  form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the modules is listed, in file order.
-/
import SvelteSyntax.Pkg10TemplateTags02
import SvelteSyntax.Pkg10TemplateTags02Special
import SvelteSyntax.Pkg10TemplateTags02Decl
import SvelteSyntax.Pkg10TemplateTags02Snippet
import SvelteSyntax.Pkg10TemplateTags02Command
import SvelteSyntax.Pkg10TemplateTags02Examples

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.nodeNTs_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.nodeNTs_closed

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.avoids_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.avoids_frames

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.outer_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.outer_frames

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Clean.find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Clean.find

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Clean.any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Clean.any

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Clean.filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Clean.filter

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Clean.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Clean.cons

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.clean_start' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.clean_start

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.backWhile_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.backWhile_eq

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.AtTag.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.AtTag.size

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.AtTag.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.AtTag.before

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.AtTag.notWs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.AtTag.notWs

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.tagAt_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.tagAt_special

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.no_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.no_cont

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.tagCode_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.tagCode_special

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.clean_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.clean_frames

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.specific_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.specific_special

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.no_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.no_block

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.findSome_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.findSome_const

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.css_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.css_none

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.classify_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.classify_rest

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.specific_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.specific_step

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.special_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.special_unknown

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.special_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.special_space

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.allow_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.allow_low

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.rejected_of_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.rejected_of_root

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.root_of_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.root_of_node

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.reserved_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.reserved_at

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.node_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.node_special

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.special_around' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.special_around

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.special_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.special_in

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.agree

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.unknown_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.unknown_tag

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.name_whitespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.name_whitespace

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.debug_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.debug_tight

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Keeps.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Keeps.trans

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Keeps.of_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Keeps.of_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.add_decls' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.add_decls

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.decls_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.decls_kept

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.type_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.type_low

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.code_of_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.code_of_decl

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.word_letter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.word_letter

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.invalid_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.invalid_tag

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.declStepOne_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.declStepOne_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.invalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.invalid_iff

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.invalid_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.invalid_type

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.SnippetTag.lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.SnippetTag.lit

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.snippet_whitespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.snippet_whitespace

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.part_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.part_none

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.reserved_at_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.reserved_at_word

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.no_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.no_name

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.snippet_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.snippet_name

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.code_or_retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.code_or_retry

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.paren_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.paren_none

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.paren_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.paren_run

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.snippet_parameters_required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.snippet_parameters_required

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.list_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.list_code

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.snippet_parameters_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.snippet_parameters_invalid

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.balanced_of_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.balanced_of_close

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.open_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.open_code

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.snippet_parameters_unclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.snippet_parameters_unclosed

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.no_retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.no_retry

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.NoSignature.none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.NoSignature.none

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.CodeOrRetry.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.CodeOrRetry.exact

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.snippet_parameters_required_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.snippet_parameters_required_exact

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.snippet_parameters_unclosed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.snippet_parameters_unclosed_exact

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.snippet_type_parameters_unclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.snippet_type_parameters_unclosed

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.signature_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.signature_total

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.tag_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.tag_answers

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.source_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.source_valid

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.tag_unicode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.tag_unicode

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.consistent_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.consistent_sound

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.retry_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.retry_sound

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.retry_ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.retry_ts

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.tagError_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.tagError_ok

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.command_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.command_special

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.command_snippet_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.command_snippet_name

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.command_snippet_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.command_snippet_parameters

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.command_snippet_unclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.command_snippet_unclosed

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.alsoBad_command' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.alsoBad_command

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.command_snippet_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.command_snippet_exact

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.command_snippet_type_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.command_snippet_type_parameters

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.command_invalid_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.command_invalid_type

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Examples.ok_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Examples.ok_of

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Examples.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Examples.root

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Examples.tagS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Examples.tagS

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Examples.not_wsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Examples.not_wsAt

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Examples.snippetTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Examples.snippetTag

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Examples.matchT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Examples.matchT

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Examples.interpOk_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Examples.interpOk_match

/-- info: 'SvelteSyntax.Pkg10TemplateTags02.Examples.openKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg10TemplateTags02.Examples.openKey
