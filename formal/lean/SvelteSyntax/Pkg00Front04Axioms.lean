/-
  Annex D.4 (SvelteSyntax): axiom audit of the work package 00-front-04 (`Pkg00Front04*.lean`), in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules is listed, in file order.
-/
import SvelteSyntax.Pkg00Front04
import SvelteSyntax.Pkg00Front04Tag
import SvelteSyntax.Pkg00Front04Default
import SvelteSyntax.Pkg00Front04Places
import SvelteSyntax.Pkg00Front04Command
import SvelteSyntax.Pkg00Front04DefaultExamples
import SvelteSyntax.Pkg00Front04Examples

/-- info: 'SvelteSyntax.Pkg00Front04.classifyNote_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.classifyNote_eq

/-- info: 'SvelteSyntax.Pkg00Front04.typedText_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.typedText_iff

/-- info: 'SvelteSyntax.Pkg00Front04.retry_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.retry_typed

/-- info: 'SvelteSyntax.Pkg00Front04.retry_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.retry_iff

/-- info: 'SvelteSyntax.Pkg00Front04.retry_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.retry_other

/-- info: 'SvelteSyntax.Pkg00Front04.retry_js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.retry_js

/-- info: 'SvelteSyntax.Pkg00Front04.noteCode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.noteCode_spec

/-- info: 'SvelteSyntax.Pkg00Front04.typeParameters_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.typeParameters_alone

/-- info: 'SvelteSyntax.Pkg00Front04.self_isNone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.self_isNone

/-- info: 'SvelteSyntax.Pkg00Front04.self_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.self_sound

/-- info: 'SvelteSyntax.Pkg00Front04.firstCode_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.firstCode_none_iff

/-- info: 'SvelteSyntax.Pkg00Front04.blk_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.blk_code

/-- info: 'SvelteSyntax.Pkg00Front04.firstCode_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.firstCode_of

/-- info: 'SvelteSyntax.Pkg00Front04.firstCode_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.firstCode_blk

/-- info: 'SvelteSyntax.Pkg00Front04.Code.of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Code.of

/-- info: 'SvelteSyntax.Pkg00Front04.Code.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Code.exact

/-- info: 'SvelteSyntax.Pkg00Front04.Code.exact_ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Code.exact_ts

/-- info: 'SvelteSyntax.Pkg00Front04.allow_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.allow_low

/-- info: 'SvelteSyntax.Pkg00Front04.EndText.of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.EndText.of

/-- info: 'SvelteSyntax.Pkg00Front04.tag_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.tag_find

/-- info: 'SvelteSyntax.Pkg00Front04.no_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.no_block

/-- info: 'SvelteSyntax.Pkg00Front04.specific_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.specific_tag

/-- info: 'SvelteSyntax.Pkg00Front04.no_specific' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.no_specific

/-- info: 'SvelteSyntax.Pkg00Front04.defaults' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.defaults

/-- info: 'SvelteSyntax.Pkg00Front04.Ends.none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Ends.none

/-- info: 'SvelteSyntax.Pkg00Front04.Ends.some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Ends.some

/-- info: 'SvelteSyntax.Pkg00Front04.Ends.ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Ends.ite

/-- info: 'SvelteSyntax.Pkg00Front04.endCode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.endCode_iff

/-- info: 'SvelteSyntax.Pkg00Front04.tagCode_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.tagCode_end

/-- info: 'SvelteSyntax.Pkg00Front04.tagCode_not_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.tagCode_not_eof

/-- info: 'SvelteSyntax.Pkg00Front04.specific_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.specific_end

/-- info: 'SvelteSyntax.Pkg00Front04.tagAt_letters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.tagAt_letters

/-- info: 'SvelteSyntax.Pkg00Front04.continuation_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.continuation_end

/-- info: 'SvelteSyntax.Pkg00Front04.cont_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.cont_end

/-- info: 'SvelteSyntax.Pkg00Front04.fix_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.fix_end

/-- info: 'SvelteSyntax.Pkg00Front04.fix_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.fix_mid

/-- info: 'SvelteSyntax.Pkg00Front04.code_of_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.code_of_tag

/-- info: 'SvelteSyntax.Pkg00Front04.allow_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.allow_in

/-- info: 'SvelteSyntax.Pkg00Front04.In.tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.In.tag

/-- info: 'SvelteSyntax.Pkg00Front04.In.special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.In.special

/-- info: 'SvelteSyntax.Pkg00Front04.In.jws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.In.jws

/-- info: 'SvelteSyntax.Pkg00Front04.In.jreq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.In.jreq

/-- info: 'SvelteSyntax.Pkg00Front04.In.jlitNo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.In.jlitNo

/-- info: 'SvelteSyntax.Pkg00Front04.failPos_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.failPos_run

/-- info: 'SvelteSyntax.Pkg00Front04.In.jextNo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.In.jextNo

/-- info: 'SvelteSyntax.Pkg00Front04.ExpressionEnd.text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.ExpressionEnd.text

/-- info: 'SvelteSyntax.Pkg00Front04.extCode_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.extCode_keep

/-- info: 'SvelteSyntax.Pkg00Front04.run_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.run_mono

/-- info: 'SvelteSyntax.Pkg00Front04.expression_tag_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.expression_tag_end

/-- info: 'SvelteSyntax.Pkg00Front04.declaration_tag_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.declaration_tag_end

/-- info: 'SvelteSyntax.Pkg00Front04.SpecialName.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.SpecialName.of

/-- info: 'SvelteSyntax.Pkg00Front04.special_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.special_tag

/-- info: 'SvelteSyntax.Pkg00Front04.special_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.special_token

/-- info: 'SvelteSyntax.Pkg00Front04.endText_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.endText_ws

/-- info: 'SvelteSyntax.Pkg00Front04.special_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.special_parse

/-- info: 'SvelteSyntax.Pkg00Front04.code_of_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.code_of_decl

/-- info: 'SvelteSyntax.Pkg00Front04.failed_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.failed_declaration

/-- info: 'SvelteSyntax.Pkg00Front04.declaration_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.declaration_code

/-- info: 'SvelteSyntax.Pkg00Front04.default_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.default_sound

/-- info: 'SvelteSyntax.Pkg00Front04.default_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.default_complete

/-- info: 'SvelteSyntax.Pkg00Front04.weak_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.weak_code

/-- info: 'SvelteSyntax.Pkg00Front04.findSome_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.findSome_mem

/-- info: 'SvelteSyntax.Pkg00Front04.code_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.code_condition

/-- info: 'SvelteSyntax.Pkg00Front04.code_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.code_only

/-- info: 'SvelteSyntax.Pkg00Front04.expected_token_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.expected_token_default

/-- info: 'SvelteSyntax.Pkg00Front04.token_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.token_condition

/-- info: 'SvelteSyntax.Pkg00Front04.whitespace_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.whitespace_condition

/-- info: 'SvelteSyntax.Pkg00Front04.identifier_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.identifier_condition

/-- info: 'SvelteSyntax.Pkg00Front04.external_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.external_condition

/-- info: 'SvelteSyntax.Pkg00Front04.js_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.js_code

/-- info: 'SvelteSyntax.Pkg00Front04.js_parse_error_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.js_parse_error_default

/-- info: 'SvelteSyntax.Pkg00Front04.node_parents' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.node_parents

/-- info: 'SvelteSyntax.Pkg00Front04.no_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.no_component

/-- info: 'SvelteSyntax.Pkg00Front04.node_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.node_outside

/-- info: 'SvelteSyntax.Pkg00Front04.comment_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.comment_condition

/-- info: 'SvelteSyntax.Pkg00Front04.comment_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.comment_code

/-- info: 'SvelteSyntax.Pkg00Front04.place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.place

/-- info: 'SvelteSyntax.Pkg00Front04.missing_whitespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.missing_whitespace

/-- info: 'SvelteSyntax.Pkg00Front04.missing_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.missing_name

/-- info: 'SvelteSyntax.Pkg00Front04.identifier_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.identifier_codes

/-- info: 'SvelteSyntax.Pkg00Front04.bad_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.bad_pattern

/-- info: 'SvelteSyntax.Pkg00Front04.pattern_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.pattern_expected

/-- info: 'SvelteSyntax.Pkg00Front04.pattern_brackets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.pattern_brackets

/-- info: 'SvelteSyntax.Pkg00Front04.type_parameters_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.type_parameters_literal

/-- info: 'SvelteSyntax.Pkg00Front04.bad_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.bad_expression

/-- info: 'SvelteSyntax.Pkg00Front04.bad_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.bad_parameters

/-- info: 'SvelteSyntax.Pkg00Front04.absent_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.absent_literal

/-- info: 'SvelteSyntax.Pkg00Front04.unfinished_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.unfinished_tag

/-- info: 'SvelteSyntax.Pkg00Front04.parameters_not_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.parameters_not_counted

/-- info: 'SvelteSyntax.Pkg00Front04.rejected_parameters_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.rejected_parameters_counted

/-- info: 'SvelteSyntax.Pkg00Front04.no_type_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.no_type_parameters

/-- info: 'SvelteSyntax.Pkg00Front04.endsWell_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.endsWell_sound

/-- info: 'SvelteSyntax.Pkg00Front04.regular_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.regular_sound

/-- info: 'SvelteSyntax.Pkg00Front04.note_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.note_setting

/-- info: 'SvelteSyntax.Pkg00Front04.command_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.command_code

/-- info: 'SvelteSyntax.Pkg00Front04.DefaultExamples.codesOf_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.DefaultExamples.codesOf_complete

/-- info: 'SvelteSyntax.Pkg00Front04.DefaultExamples.tagCodesOf_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.DefaultExamples.tagCodesOf_complete

/-- info: 'SvelteSyntax.Pkg00Front04.DefaultExamples.only_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.DefaultExamples.only_sound

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.not_ws'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.not_ws'

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.root

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.read

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.index

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.context

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.begins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.begins

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.bracketsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.bracketsOf

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.bracket_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.bracket_code

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.well' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.well

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.exT_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.exT_answers

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.declaration

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.snippet

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.matchOf'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.matchOf'

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.exTS_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.exTS_tree

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.exTS_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.exTS_typed

/-- info: 'SvelteSyntax.Pkg00Front04.Examples.exTS_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front04.Examples.exTS_code
