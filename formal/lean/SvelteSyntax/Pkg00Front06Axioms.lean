/-
  Annex D.4 (SvelteSyntax): axiom audit of the work package 00-front-06 (`Pkg00Front06*.lean`), in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules is listed, in file order.
-/
import SvelteSyntax.Pkg00Front06
import SvelteSyntax.Pkg00Front06Script
import SvelteSyntax.Pkg00Front06Externals
import SvelteSyntax.Pkg00Front06Code
import SvelteSyntax.Pkg00Front06Req
import SvelteSyntax.Pkg00Front06Sheet
import SvelteSyntax.Pkg00Front06Command
import SvelteSyntax.Pkg00Front06Examples

/-- info: 'SvelteSyntax.Pkg00Front06.bindAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.bindAt_iff

/-- info: 'SvelteSyntax.Pkg00Front06.tok_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.tok_size

/-- info: 'SvelteSyntax.Pkg00Front06.annotated_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.annotated_bounds

/-- info: 'SvelteSyntax.Pkg00Front06.Param.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Param.bounds

/-- info: 'SvelteSyntax.Pkg00Front06.param_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.param_iff

/-- info: 'SvelteSyntax.Pkg00Front06.dots_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.dots_lt

/-- info: 'SvelteSyntax.Pkg00Front06.params_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.params_iff

/-- info: 'SvelteSyntax.Pkg00Front06.Params.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Params.bounds

/-- info: 'SvelteSyntax.Pkg00Front06.lineBreak_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.lineBreak_iff

/-- info: 'SvelteSyntax.Pkg00Front06.ended_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.ended_iff

/-- info: 'SvelteSyntax.Pkg00Front06.declarator_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.declarator_iff

/-- info: 'SvelteSyntax.Pkg00Front06.Declarator.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Declarator.bounds

/-- info: 'SvelteSyntax.Pkg00Front06.declarators_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.declarators_iff

/-- info: 'SvelteSyntax.Pkg00Front06.Declarators.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Declarators.bounds

/-- info: 'SvelteSyntax.Pkg00Front06.get_of_hasAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.get_of_hasAt

/-- info: 'SvelteSyntax.Pkg00Front06.keyword_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.keyword_bounds

/-- info: 'SvelteSyntax.Pkg00Front06.declaration_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.declaration_iff

/-- info: 'SvelteSyntax.Pkg00Front06.Declaration.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Declaration.bounds

/-- info: 'SvelteSyntax.Pkg00Front06.upTo_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.upTo_get

/-- info: 'SvelteSyntax.Pkg00Front06.upTo_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.upTo_lt

/-- info: 'SvelteSyntax.Pkg00Front06.upTo_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.upTo_ge

/-- info: 'SvelteSyntax.Pkg00Front06.upTo_size' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.upTo_size

/-- info: 'SvelteSyntax.Pkg00Front06.InString.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.InString.le

/-- info: 'SvelteSyntax.Pkg00Front06.InTemplate.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.InTemplate.le

/-- info: 'SvelteSyntax.Pkg00Front06.InString.none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.InString.none

/-- info: 'SvelteSyntax.Pkg00Front06.InTemplate.none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.InTemplate.none

/-- info: 'SvelteSyntax.Pkg00Front06.step_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.step_bounds

/-- info: 'SvelteSyntax.Pkg00Front06.scan_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.scan_sound

/-- info: 'SvelteSyntax.Pkg00Front06.scan_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.scan_complete

/-- info: 'SvelteSyntax.Pkg00Front06.scan_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.scan_iff

/-- info: 'SvelteSyntax.Pkg00Front06.no_tokens' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.no_tokens

/-- info: 'SvelteSyntax.Pkg00Front06.contentOk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.contentOk_iff

/-- info: 'SvelteSyntax.Pkg00Front06.Gap.tok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Gap.tok

/-- info: 'SvelteSyntax.Pkg00Front06.tok_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.tok_open

/-- info: 'SvelteSyntax.Pkg00Front06.inside_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.inside_fails

/-- info: 'SvelteSyntax.Pkg00Front06.hashbang_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.hashbang_fails

/-- info: 'SvelteSyntax.Pkg00Front06.tok_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.tok_line

/-- info: 'SvelteSyntax.Pkg00Front06.line_comment_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.line_comment_tokens

/-- info: 'SvelteSyntax.Pkg00Front06.parameters_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.parameters_iff

/-- info: 'SvelteSyntax.Pkg00Front06.listAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.listAt_iff

/-- info: 'SvelteSyntax.Pkg00Front06.scan_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.scan_closed

/-- info: 'SvelteSyntax.Pkg00Front06.snippetParameters_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.snippetParameters_iff

/-- info: 'SvelteSyntax.Pkg00Front06.lexicalDeclaration_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.lexicalDeclaration_eq

/-- info: 'SvelteSyntax.Pkg00Front06.text_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.text_get

/-- info: 'SvelteSyntax.Pkg00Front06.word_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.word_first

/-- info: 'SvelteSyntax.Pkg00Front06.hasAt_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.hasAt_first

/-- info: 'SvelteSyntax.Pkg00Front06.word_of_keyword' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.word_of_keyword

/-- info: 'SvelteSyntax.Pkg00Front06.keyword_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.keyword_type

/-- info: 'SvelteSyntax.Pkg00Front06.lexicalDeclaration_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.lexicalDeclaration_iff

/-- info: 'SvelteSyntax.Pkg00Front06.scriptEnd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.scriptEnd_iff

/-- info: 'SvelteSyntax.Pkg00Front06.EndTagAt.get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.EndTagAt.get

/-- info: 'SvelteSyntax.Pkg00Front06.EndTagAt.lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.EndTagAt.lt

/-- info: 'SvelteSyntax.Pkg00Front06.firstFrom_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.firstFrom_iff

/-- info: 'SvelteSyntax.Pkg00Front06.firstEnd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.firstEnd_iff

/-- info: 'SvelteSyntax.Pkg00Front06.FirstEnd.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.FirstEnd.unique

/-- info: 'SvelteSyntax.Pkg00Front06.program_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.program_iff

/-- info: 'SvelteSyntax.Pkg00Front06.root_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.root_run

/-- info: 'SvelteSyntax.Pkg00Front06.scriptStart_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.scriptStart_parts

/-- info: 'SvelteSyntax.Pkg00Front06.piece_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.piece_run

/-- info: 'SvelteSyntax.Pkg00Front06.script_at_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.script_at_start

/-- info: 'SvelteSyntax.Pkg00Front06.script_at_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.script_at_run

/-- info: 'SvelteSyntax.Pkg00Front06.script_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.script_code

/-- info: 'SvelteSyntax.Pkg00Front06.parts_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.parts_answers

/-- info: 'SvelteSyntax.Pkg00Front06.parts_declarations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.parts_declarations

/-- info: 'SvelteSyntax.Pkg00Front06.parts_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.parts_parameters

/-- info: 'SvelteSyntax.Pkg00Front06.parameter_forms' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.parameter_forms

/-- info: 'SvelteSyntax.Pkg00Front06.parameters_arrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.parameters_arrow

/-- info: 'SvelteSyntax.Pkg00Front06.arrow_skipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.arrow_skipped

/-- info: 'SvelteSyntax.Pkg00Front06.closed_not_arrow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.closed_not_arrow

/-- info: 'SvelteSyntax.Pkg00Front06.type_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.type_parameters

/-- info: 'SvelteSyntax.Pkg00Front06.tok_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.tok_of_run

/-- info: 'SvelteSyntax.Pkg00Front06.Declarators.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Declarators.next

/-- info: 'SvelteSyntax.Pkg00Front06.ended_in_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.ended_in_tag

/-- info: 'SvelteSyntax.Pkg00Front06.declaration_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.declaration_match

/-- info: 'SvelteSyntax.Pkg00Front06.type_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.type_statement

/-- info: 'SvelteSyntax.Pkg00Front06.type_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.type_expression

/-- info: 'SvelteSyntax.Pkg00Front06.script_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.script_rejected

/-- info: 'SvelteSyntax.Pkg00Front06.program_end_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.program_end_tag

/-- info: 'SvelteSyntax.Pkg00Front06.no_hashbang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.no_hashbang

/-- info: 'SvelteSyntax.Pkg00Front06.undeclared_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.undeclared_export

/-- info: 'SvelteSyntax.Pkg00Front06.cssEnd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.cssEnd_eq

/-- info: 'SvelteSyntax.Pkg00Front06.styleSheet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.styleSheet_iff

/-- info: 'SvelteSyntax.Pkg00Front06.Contains.match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Contains.match

/-- info: 'SvelteSyntax.Pkg00Front06.css_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.css_any

/-- info: 'SvelteSyntax.Pkg00Front06.style_first_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.style_first_complete

/-- info: 'SvelteSyntax.Pkg00Front06.style_first_well_formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.style_first_well_formed

/-- info: 'SvelteSyntax.Pkg00Front06.parts_note' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.parts_note

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.matched

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.opening

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.closing

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.listed

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.noList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.noList

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.named

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.not_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.not_ws

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.angle

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.declared

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.first

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.reached' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.reached

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.ended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.ended

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.no_declarations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.no_declarations

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.item_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.item_before

/-- info: 'SvelteSyntax.Pkg00Front06.Examples.sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front06.Examples.sheet
