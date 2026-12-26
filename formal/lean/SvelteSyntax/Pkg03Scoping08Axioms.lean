/-
  Annex D.4 (SvelteSyntax): axiom audit of the work package 03-scoping-08 (`Pkg03Scoping08*.lean`), in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules is listed, in file order.
-/
import SvelteSyntax.Pkg03Scoping08Detect
import SvelteSyntax.Pkg03Scoping08Early
import SvelteSyntax.Pkg03Scoping08
import SvelteSyntax.Pkg03Scoping08Examples

/-- info: 'SvelteSyntax.Pkg03Scoping08.Closed.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Closed.right

/-- info: 'SvelteSyntax.Pkg03Scoping08.tail_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.tail_split

/-- info: 'SvelteSyntax.Pkg03Scoping08.quoted_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.quoted_in

/-- info: 'SvelteSyntax.Pkg03Scoping08.tsAttr_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.tsAttr_in

/-- info: 'SvelteSyntax.Pkg03Scoping08.tsAttrs_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.tsAttrs_in

/-- info: 'SvelteSyntax.Pkg03Scoping08.place_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.place_in

/-- info: 'SvelteSyntax.Pkg03Scoping08.tsScript_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.tsScript_parts

/-- info: 'SvelteSyntax.Pkg03Scoping08.no_lang_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.no_lang_script

/-- info: 'SvelteSyntax.Pkg03Scoping08.exists_many1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.exists_many1

/-- info: 'SvelteSyntax.Pkg03Scoping08.name_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.name_ok

/-- info: 'SvelteSyntax.Pkg03Scoping08.Pairs.pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Pairs.pass

/-- info: 'SvelteSyntax.Pkg03Scoping08.head_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.head_flatMap

/-- info: 'SvelteSyntax.Pkg03Scoping08.many_head' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.many_head

/-- info: 'SvelteSyntax.Pkg03Scoping08.value_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.value_head

/-- info: 'SvelteSyntax.Pkg03Scoping08.after_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.after_value

/-- info: 'SvelteSyntax.Pkg03Scoping08.LangValue.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.LangValue.head

/-- info: 'SvelteSyntax.Pkg03Scoping08.lang_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.lang_once

/-- info: 'SvelteSyntax.Pkg03Scoping08.lang_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.lang_script

/-- info: 'SvelteSyntax.Pkg03Scoping08.afterComment_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.afterComment_le

/-- info: 'SvelteSyntax.Pkg03Scoping08.open_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.open_le

/-- info: 'SvelteSyntax.Pkg03Scoping08.isTsFrom_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.isTsFrom_eq

/-- info: 'SvelteSyntax.Pkg03Scoping08.isTs_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.isTs_skip

/-- info: 'SvelteSyntax.Pkg03Scoping08.isTs_comment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.isTs_comment

/-- info: 'SvelteSyntax.Pkg03Scoping08.isTs_tag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.isTs_tag

/-- info: 'SvelteSyntax.Pkg03Scoping08.Differs.ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Differs.ne

/-- info: 'SvelteSyntax.Pkg03Scoping08.comment_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.comment_end

/-- info: 'SvelteSyntax.Pkg03Scoping08.Silent.skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Silent.skip

/-- info: 'SvelteSyntax.Pkg03Scoping08.first_lang_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.first_lang_decides

/-- info: 'SvelteSyntax.Pkg03Scoping08.no_lang_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.no_lang_false

/-- info: 'SvelteSyntax.Pkg03Scoping08.simple_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.simple_iff

/-- info: 'SvelteSyntax.Pkg03Scoping08.assignable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.assignable_iff

/-- info: 'SvelteSyntax.Pkg03Scoping08.allAssignable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.allAssignable_iff

/-- info: 'SvelteSyntax.Pkg03Scoping08.ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.ok_iff

/-- info: 'SvelteSyntax.Pkg03Scoping08.applyEarly_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.applyEarly_iff

/-- info: 'SvelteSyntax.Pkg03Scoping08.Violation.isError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Violation.isError

/-- info: 'SvelteSyntax.Pkg03Scoping08.violation_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.violation_none

/-- info: 'SvelteSyntax.Pkg03Scoping08.violation_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.violation_parameters

/-- info: 'SvelteSyntax.Pkg03Scoping08.violation_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.violation_declaration

/-- info: 'SvelteSyntax.Pkg03Scoping08.invalid_targets' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.invalid_targets

/-- info: 'SvelteSyntax.Pkg03Scoping08.leaves_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.leaves_ok

/-- info: 'SvelteSyntax.Pkg03Scoping08.forest_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.forest_ok

/-- info: 'SvelteSyntax.Pkg03Scoping08.component_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.component_iff

/-- info: 'SvelteSyntax.Pkg03Scoping08.one_parser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.one_parser

/-- info: 'SvelteSyntax.Pkg03Scoping08.ts_lang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.ts_lang

/-- info: 'SvelteSyntax.Pkg03Scoping08.lang_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.lang_decides

/-- info: 'SvelteSyntax.Pkg03Scoping08.code_js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.code_js

/-- info: 'SvelteSyntax.Pkg03Scoping08.js_place_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.js_place_code

/-- info: 'SvelteSyntax.Pkg03Scoping08.place_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.place_code

/-- info: 'SvelteSyntax.Pkg03Scoping08.not_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.not_accepted

/-- info: 'SvelteSyntax.Pkg03Scoping08.ts_syntax_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.ts_syntax_code

/-- info: 'SvelteSyntax.Pkg03Scoping08.violation_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.violation_rejected

/-- info: 'SvelteSyntax.Pkg03Scoping08.early_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.early_error

/-- info: 'SvelteSyntax.Pkg03Scoping08.accepted_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.accepted_clean

/-- info: 'SvelteSyntax.Pkg03Scoping08.clean_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.clean_iff

/-- info: 'SvelteSyntax.Pkg03Scoping08.answer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.answer_clean

/-- info: 'SvelteSyntax.Pkg03Scoping08.tag_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.tag_start

/-- info: 'SvelteSyntax.Pkg03Scoping08.tag_start_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.tag_start_close

/-- info: 'SvelteSyntax.Pkg03Scoping08.parenthesized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.parenthesized

/-- info: 'SvelteSyntax.Pkg03Scoping08.Examples.noSub_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Examples.noSub_sound

/-- info: 'SvelteSyntax.Pkg03Scoping08.Examples.closed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Examples.closed_sound

/-- info: 'SvelteSyntax.Pkg03Scoping08.Examples.silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Examples.silent

/-- info: 'SvelteSyntax.Pkg03Scoping08.Examples.space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Examples.space

/-- info: 'SvelteSyntax.Pkg03Scoping08.Examples.js_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Examples.js_tag

/-- info: 'SvelteSyntax.Pkg03Scoping08.Examples.okIs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Examples.okIs_sound

/-- info: 'SvelteSyntax.Pkg03Scoping08.Examples.openRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Examples.openRoot

/-- info: 'SvelteSyntax.Pkg03Scoping08.Examples.if_delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Examples.if_delete

/-- info: 'SvelteSyntax.Pkg03Scoping08.Examples.tag_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Examples.tag_call

/-- info: 'SvelteSyntax.Pkg03Scoping08.Examples.script_delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Examples.script_delete

/-- info: 'SvelteSyntax.Pkg03Scoping08.Examples.attribute_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg03Scoping08.Examples.attribute_call
