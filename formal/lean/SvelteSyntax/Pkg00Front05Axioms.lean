/-
  Annex D.4 (SvelteSyntax): axiom audit of the work package 00-front-05 (`Pkg00Front05*.lean`), in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules is listed, in file order.
-/
import SvelteSyntax.Pkg00Front05
import SvelteSyntax.Pkg00Front05Binding
import SvelteSyntax.Pkg00Front05Externals
import SvelteSyntax.Pkg00Front05Tag
import SvelteSyntax.Pkg00Front05Req
import SvelteSyntax.Pkg00Front05Goal
import SvelteSyntax.Pkg00Front05Command
import SvelteSyntax.Pkg00Front05Examples

/-- info: 'SvelteSyntax.Pkg00Front05.lt_of_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.lt_of_get

/-- info: 'SvelteSyntax.Pkg00Front05.lineEnd_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.lineEnd_spec

/-- info: 'SvelteSyntax.Pkg00Front05.blockEnd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.blockEnd_spec

/-- info: 'SvelteSyntax.Pkg00Front05.Comment.unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Comment.unique

/-- info: 'SvelteSyntax.Pkg00Front05.commentAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.commentAt_iff

/-- info: 'SvelteSyntax.Pkg00Front05.commentAt_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.commentAt_open

/-- info: 'SvelteSyntax.Pkg00Front05.Comment.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Comment.lt

/-- info: 'SvelteSyntax.Pkg00Front05.Comment.not_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Comment.not_ws

/-- info: 'SvelteSyntax.Pkg00Front05.skipTrivia_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.skipTrivia_iff

/-- info: 'SvelteSyntax.Pkg00Front05.trivia_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.trivia_iff

/-- info: 'SvelteSyntax.Pkg00Front05.Trivia.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Trivia.unique

/-- info: 'SvelteSyntax.Pkg00Front05.Trivia.end' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Trivia.end

/-- info: 'SvelteSyntax.Pkg00Front05.Trivia.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Trivia.refl

/-- info: 'SvelteSyntax.Pkg00Front05.Trivia.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Trivia.le

/-- info: 'SvelteSyntax.Pkg00Front05.Trivia.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Trivia.run

/-- info: 'SvelteSyntax.Pkg00Front05.Trivia.size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Trivia.size

/-- info: 'SvelteSyntax.Pkg00Front05.Trivia.of_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Trivia.of_run

/-- info: 'SvelteSyntax.Pkg00Front05.Trivia.before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Trivia.before

/-- info: 'SvelteSyntax.Pkg00Front05.tok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.tok_iff

/-- info: 'SvelteSyntax.Pkg00Front05.tok_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.tok_le

/-- info: 'SvelteSyntax.Pkg00Front05.tok_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.tok_comment

/-- info: 'SvelteSyntax.Pkg00Front05.tok_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.tok_space

/-- info: 'SvelteSyntax.Pkg00Front05.conclude_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.conclude_iff

/-- info: 'SvelteSyntax.Pkg00Front05.run_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.run_iff

/-- info: 'SvelteSyntax.Pkg00Front05.assign_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.assign_iff

/-- info: 'SvelteSyntax.Pkg00Front05.Run.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Run.bounds

/-- info: 'SvelteSyntax.Pkg00Front05.Run.range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Run.range

/-- info: 'SvelteSyntax.Pkg00Front05.Run.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Run.before

/-- info: 'SvelteSyntax.Pkg00Front05.operands_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.operands_iff

/-- info: 'SvelteSyntax.Pkg00Front05.parse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.parse_iff

/-- info: 'SvelteSyntax.Pkg00Front05.Operands.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Operands.bounds

/-- info: 'SvelteSyntax.Pkg00Front05.Parsed.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Parsed.bounds

/-- info: 'SvelteSyntax.Pkg00Front05.Operands.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Operands.before

/-- info: 'SvelteSyntax.Pkg00Front05.Parsed.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Parsed.before

/-- info: 'SvelteSyntax.Pkg00Front05.Parsed.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Parsed.unique

/-- info: 'SvelteSyntax.Pkg00Front05.Tokens.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Tokens.run

/-- info: 'SvelteSyntax.Pkg00Front05.BadNext.no_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.BadNext.no_run

/-- info: 'SvelteSyntax.Pkg00Front05.bad_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.bad_next

/-- info: 'SvelteSyntax.Pkg00Front05.bad_next_operand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.bad_next_operand

/-- info: 'SvelteSyntax.Pkg00Front05.leaf_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.leaf_lt

/-- info: 'SvelteSyntax.Pkg00Front05.tokIs_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.tokIs_iff

/-- info: 'SvelteSyntax.Pkg00Front05.afterAssign_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.afterAssign_iff

/-- info: 'SvelteSyntax.Pkg00Front05.bind_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.bind_sound

/-- info: 'SvelteSyntax.Pkg00Front05.tokIs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.tokIs_le

/-- info: 'SvelteSyntax.Pkg00Front05.Bind.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Bind.bounds

/-- info: 'SvelteSyntax.Pkg00Front05.Bind.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Bind.complete

/-- info: 'SvelteSyntax.Pkg00Front05.bindingPattern_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.bindingPattern_iff

/-- info: 'SvelteSyntax.Pkg00Front05.Bind.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Bind.unique

/-- info: 'SvelteSyntax.Pkg00Front05.bind_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.bind_comment

/-- info: 'SvelteSyntax.Pkg00Front05.NotBinding.member' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.NotBinding.member

/-- info: 'SvelteSyntax.Pkg00Front05.Target.none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Target.none

/-- info: 'SvelteSyntax.Pkg00Front05.externalExpression_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.externalExpression_iff

/-- info: 'SvelteSyntax.Pkg00Front05.asBefore_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.asBefore_iff

/-- info: 'SvelteSyntax.Pkg00Front05.LastAs.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.LastAs.unique

/-- info: 'SvelteSyntax.Pkg00Front05.eachParse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.eachParse_iff

/-- info: 'SvelteSyntax.Pkg00Front05.DropAs.has' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.DropAs.has

/-- info: 'SvelteSyntax.Pkg00Front05.dropAs_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.dropAs_other

/-- info: 'SvelteSyntax.Pkg00Front05.dropAs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.dropAs_sound

/-- info: 'SvelteSyntax.Pkg00Front05.dropAsList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.dropAsList_sound

/-- info: 'SvelteSyntax.Pkg00Front05.DropAs.eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.DropAs.eq

/-- info: 'SvelteSyntax.Pkg00Front05.dropAs_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.dropAs_none

/-- info: 'SvelteSyntax.Pkg00Front05.eachExpression_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.eachExpression_iff

/-- info: 'SvelteSyntax.Pkg00Front05.identifierEnd_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.identifierEnd_congr

/-- info: 'SvelteSyntax.Pkg00Front05.within_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.within_eq

/-- info: 'SvelteSyntax.Pkg00Front05.guard_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.guard_within

/-- info: 'SvelteSyntax.Pkg00Front05.ecmaExt_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.ecmaExt_expression

/-- info: 'SvelteSyntax.Pkg00Front05.ecmaExt_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.ecmaExt_each

/-- info: 'SvelteSyntax.Pkg00Front05.ecmaExt_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.ecmaExt_pattern

/-- info: 'SvelteSyntax.Pkg00Front05.ecmaExt_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.ecmaExt_answers

/-- info: 'SvelteSyntax.Pkg00Front05.ecmaExt_unicode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.ecmaExt_unicode

/-- info: 'SvelteSyntax.Pkg00Front05.expression_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.expression_of

/-- info: 'SvelteSyntax.Pkg00Front05.no_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.no_expression

/-- info: 'SvelteSyntax.Pkg00Front05.part_yes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.part_yes

/-- info: 'SvelteSyntax.Pkg00Front05.star_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.star_parts

/-- info: 'SvelteSyntax.Pkg00Front05.name_of_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.name_of_match

/-- info: 'SvelteSyntax.Pkg00Front05.part_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.part_size

/-- info: 'SvelteSyntax.Pkg00Front05.reserved_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.reserved_iff

/-- info: 'SvelteSyntax.Pkg00Front05.patternEnd_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.patternEnd_name

/-- info: 'SvelteSyntax.Pkg00Front05.patternEnd_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.patternEnd_binding

/-- info: 'SvelteSyntax.Pkg00Front05.markerNTs_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.markerNTs_closed

/-- info: 'SvelteSyntax.Pkg00Front05.avoids_marker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.avoids_marker

/-- info: 'SvelteSyntax.Pkg00Front05.marker_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.marker_frames

/-- info: 'SvelteSyntax.Pkg00Front05.marker_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.marker_low

/-- info: 'SvelteSyntax.Pkg00Front05.NoMarker.match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.NoMarker.match

/-- info: 'SvelteSyntax.Pkg00Front05.marker_tagAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.marker_tagAt

/-- info: 'SvelteSyntax.Pkg00Front05.marker_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.marker_block

/-- info: 'SvelteSyntax.Pkg00Front05.marker_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.marker_find

/-- info: 'SvelteSyntax.Pkg00Front05.marker_specific' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.marker_specific

/-- info: 'SvelteSyntax.Pkg00Front05.expression_tag_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.expression_tag_plain

/-- info: 'SvelteSyntax.Pkg00Front05.expression_tag_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.expression_tag_comment

/-- info: 'SvelteSyntax.Pkg00Front05.expression_tag_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.expression_tag_bad

/-- info: 'SvelteSyntax.Pkg00Front05.expression_tag_end_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.expression_tag_end_comment

/-- info: 'SvelteSyntax.Pkg00Front05.run_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.run_refl

/-- info: 'SvelteSyntax.Pkg00Front05.js_note' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.js_note

/-- info: 'SvelteSyntax.Pkg00Front05.tag_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.tag_matches

/-- info: 'SvelteSyntax.Pkg00Front05.parsed_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.parsed_tag

/-- info: 'SvelteSyntax.Pkg00Front05.expression_comments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.expression_comments

/-- info: 'SvelteSyntax.Pkg00Front05.expression_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.expression_sequence

/-- info: 'SvelteSyntax.Pkg00Front05.BadToken.none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.BadToken.none

/-- info: 'SvelteSyntax.Pkg00Front05.expression_next_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.expression_next_token

/-- info: 'SvelteSyntax.Pkg00Front05.expression_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.expression_stops

/-- info: 'SvelteSyntax.Pkg00Front05.each_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.each_opens

/-- info: 'SvelteSyntax.Pkg00Front05.each_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.each_of

/-- info: 'SvelteSyntax.Pkg00Front05.strip'_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.strip'_other

/-- info: 'SvelteSyntax.Pkg00Front05.first_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.first_of

/-- info: 'SvelteSyntax.Pkg00Front05.each_no_as' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.each_no_as

/-- info: 'SvelteSyntax.Pkg00Front05.each_no_as_operand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.each_no_as_operand

/-- info: 'SvelteSyntax.Pkg00Front05.each_no_as_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.each_no_as_whole

/-- info: 'SvelteSyntax.Pkg00Front05.each_no_as_parentheses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.each_no_as_parentheses

/-- info: 'SvelteSyntax.Pkg00Front05.each_no_as_parentheses_ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.each_no_as_parentheses_ts

/-- info: 'SvelteSyntax.Pkg00Front05.each_ts_as' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.each_ts_as

/-- info: 'SvelteSyntax.Pkg00Front05.each_hidden_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.each_hidden_suffix

/-- info: 'SvelteSyntax.Pkg00Front05.pattern_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.pattern_plain

/-- info: 'SvelteSyntax.Pkg00Front05.pattern_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.pattern_iff

/-- info: 'SvelteSyntax.Pkg00Front05.pattern_identifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.pattern_identifier

/-- info: 'SvelteSyntax.Pkg00Front05.bracket_begins' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.bracket_begins

/-- info: 'SvelteSyntax.Pkg00Front05.pattern_destructuring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.pattern_destructuring

/-- info: 'SvelteSyntax.Pkg00Front05.pattern_comments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.pattern_comments

/-- info: 'SvelteSyntax.Pkg00Front05.no_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.no_binding

/-- info: 'SvelteSyntax.Pkg00Front05.pattern_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.pattern_invalid

/-- info: 'SvelteSyntax.Pkg00Front05.pattern_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.pattern_binding

/-- info: 'SvelteSyntax.Pkg00Front05.typeText_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.typeText_size

/-- info: 'SvelteSyntax.Pkg00Front05.pattern_type_annotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.pattern_type_annotation

/-- info: 'SvelteSyntax.Pkg00Front05.StrictError.none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.StrictError.none

/-- info: 'SvelteSyntax.Pkg00Front05.module_goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.module_goal

/-- info: 'SvelteSyntax.Pkg00Front05.strictError_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.strictError_sound

/-- info: 'SvelteSyntax.Pkg00Front05.ecma_note' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.ecma_note

/-- info: 'SvelteSyntax.Pkg00Front05.Examples.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Examples.root

/-- info: 'SvelteSyntax.Pkg00Front05.Examples.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Examples.valid

/-- info: 'SvelteSyntax.Pkg00Front05.Examples.trivia' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Examples.trivia

/-- info: 'SvelteSyntax.Pkg00Front05.Examples.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Examples.reads

/-- info: 'SvelteSyntax.Pkg00Front05.Examples.parses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Examples.parses

/-- info: 'SvelteSyntax.Pkg00Front05.Examples.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Examples.plain

/-- info: 'SvelteSyntax.Pkg00Front05.Examples.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Examples.two

/-- info: 'SvelteSyntax.Pkg00Front05.Examples.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Examples.reach

/-- info: 'SvelteSyntax.Pkg00Front05.Examples.embedded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Examples.embedded

/-- info: 'SvelteSyntax.Pkg00Front05.Examples.context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Examples.context

/-- info: 'SvelteSyntax.Pkg00Front05.Examples.brackets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Examples.brackets

/-- info: 'SvelteSyntax.Pkg00Front05.Examples.no_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front05.Examples.no_bind
