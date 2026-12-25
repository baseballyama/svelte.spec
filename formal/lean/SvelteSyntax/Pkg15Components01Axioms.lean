/-
  Annex D.4 (SvelteSyntax): axiom audit of the component elements (work package 15-components-01,
  sec-component-elements-syntax), in the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails
  the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules `Pkg15Components01*` is listed,
  in file order.
-/
import SvelteSyntax.Pkg15Components01Theorems
import SvelteSyntax.Pkg15Components01Examples

/-- info: 'SvelteSyntax.Pkg15Components01.classifyCmp_eq_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.classifyCmp_eq_int

/-- info: 'SvelteSyntax.Pkg15Components01.syntaxErrorCmp_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.syntaxErrorCmp_none_iff

/-- info: 'SvelteSyntax.Pkg15Components01.fresh_rules' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.fresh_rules

/-- info: 'SvelteSyntax.Pkg15Components01.Inner.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Inner.mono

/-- info: 'SvelteSyntax.Pkg15Components01.Inner.sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Inner.sub

/-- info: 'SvelteSyntax.Pkg15Components01.Inner.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Inner.call

/-- info: 'SvelteSyntax.Pkg15Components01.star_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.star_closed

/-- info: 'SvelteSyntax.Pkg15Components01.traceL_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.traceL_closed

/-- info: 'SvelteSyntax.Pkg15Components01.runL_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.runL_closed

/-- info: 'SvelteSyntax.Pkg15Components01.Rejected.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Rejected.code

/-- info: 'SvelteSyntax.Pkg15Components01.Rejected.code_ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Rejected.code_ts

/-- info: 'SvelteSyntax.Pkg15Components01.Rejected.code_js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Rejected.code_js

/-- info: 'SvelteSyntax.Pkg15Components01.allowed_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.allowed_low

/-- info: 'SvelteSyntax.Pkg15Components01.findSome_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.findSome_last

/-- info: 'SvelteSyntax.Pkg15Components01.code_of_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.code_of_root

/-- info: 'SvelteSyntax.Pkg15Components01.code_of_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.code_of_level

/-- info: 'SvelteSyntax.Pkg15Components01.verdict_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.verdict_other

/-- info: 'SvelteSyntax.Pkg15Components01.verdict_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.verdict_text

/-- info: 'SvelteSyntax.Pkg15Components01.verdict_head' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.verdict_head

/-- info: 'SvelteSyntax.Pkg15Components01.verdict_ws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.verdict_ws

/-- info: 'SvelteSyntax.Pkg15Components01.verdict_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.verdict_end

/-- info: 'SvelteSyntax.Pkg15Components01.verdict_end_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.verdict_end_ws

/-- info: 'SvelteSyntax.Pkg15Components01.Run.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Run.trans

/-- info: 'SvelteSyntax.Pkg15Components01.Run.one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Run.one

/-- info: 'SvelteSyntax.Pkg15Components01.Run.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Run.mono

/-- info: 'SvelteSyntax.Pkg15Components01.stop_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.stop_unique

/-- info: 'SvelteSyntax.Pkg15Components01.nameEnd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.nameEnd_iff

/-- info: 'SvelteSyntax.Pkg15Components01.ref23_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.ref23_stop

/-- info: 'SvelteSyntax.Pkg15Components01.ref23_of_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.ref23_of_stop

/-- info: 'SvelteSyntax.Pkg15Components01.name_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.name_run

/-- info: 'SvelteSyntax.Pkg15Components01.name_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.name_of_run

/-- info: 'SvelteSyntax.Pkg15Components01.isWs_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.isWs_ascii

/-- info: 'SvelteSyntax.Pkg15Components01.part_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.part_run

/-- info: 'SvelteSyntax.Pkg15Components01.star_chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.star_chars

/-- info: 'SvelteSyntax.Pkg15Components01.plus_chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.plus_chars

/-- info: 'SvelteSyntax.Pkg15Components01.comp_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.comp_name

/-- info: 'SvelteSyntax.Pkg15Components01.CompName.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.CompName.lt

/-- info: 'SvelteSyntax.Pkg15Components01.CompName.name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.CompName.name

/-- info: 'SvelteSyntax.Pkg15Components01.CompName.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.CompName.unique

/-- info: 'SvelteSyntax.Pkg15Components01.compName_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.compName_of

/-- info: 'SvelteSyntax.Pkg15Components01.CompName.not_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.CompName.not_word

/-- info: 'SvelteSyntax.Pkg15Components01.CompName.not_svelte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.CompName.not_svelte

/-- info: 'SvelteSyntax.Pkg15Components01.CompName.not_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.CompName.not_own

/-- info: 'SvelteSyntax.Pkg15Components01.kind_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.kind_of_comp

/-- info: 'SvelteSyntax.Pkg15Components01.EndTagAt.stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.EndTagAt.stop

/-- info: 'SvelteSyntax.Pkg15Components01.nameFrom_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.nameFrom_eq

/-- info: 'SvelteSyntax.Pkg15Components01.EndTagAt.endName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.EndTagAt.endName

/-- info: 'SvelteSyntax.Pkg15Components01.EndTagAt.text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.EndTagAt.text

/-- info: 'SvelteSyntax.Pkg15Components01.EndTagAt.text_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.EndTagAt.text_other

/-- info: 'SvelteSyntax.Pkg15Components01.word_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.word_far

/-- info: 'SvelteSyntax.Pkg15Components01.begin_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.begin_of

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.second

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.lit_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.lit_low

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.lit_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.lit_in

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.no_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.no_comment

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.no_svelte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.no_svelte

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.excluded

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.others

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.node

/-- info: 'SvelteSyntax.Pkg15Components01.ref24_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.ref24_iff

/-- info: 'SvelteSyntax.Pkg15Components01.slice_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.slice_get

/-- info: 'SvelteSyntax.Pkg15Components01.slice_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.slice_length

/-- info: 'SvelteSyntax.Pkg15Components01.slice_chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.slice_chars

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.le_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.le_size

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.chars

/-- info: 'SvelteSyntax.Pkg15Components01.cap_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.cap_some

/-- info: 'SvelteSyntax.Pkg15Components01.component_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.component_iff

/-- info: 'SvelteSyntax.Pkg15Components01.node_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.node_iff

/-- info: 'SvelteSyntax.Pkg15Components01.start_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.start_closed

/-- info: 'SvelteSyntax.Pkg15Components01.Chain.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Chain.within

/-- info: 'SvelteSyntax.Pkg15Components01.Chain.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Chain.bound

/-- info: 'SvelteSyntax.Pkg15Components01.TermFail.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.TermFail.bound

/-- info: 'SvelteSyntax.Pkg15Components01.startTag_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.startTag_fails

/-- info: 'SvelteSyntax.Pkg15Components01.end_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.end_none

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.no_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.no_end

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.raw

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.enter

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.place

/-- info: 'SvelteSyntax.Pkg15Components01.Begin.dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Begin.dead

/-- info: 'SvelteSyntax.Pkg15Components01.component_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.component_rejected

/-- info: 'SvelteSyntax.Pkg15Components01.start_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.start_J

/-- info: 'SvelteSyntax.Pkg15Components01.allowed_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.allowed_name

/-- info: 'SvelteSyntax.Pkg15Components01.litK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.litK_eq

/-- info: 'SvelteSyntax.Pkg15Components01.verdict_comp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.verdict_comp

/-- info: 'SvelteSyntax.Pkg15Components01.slash_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.slash_code

/-- info: 'SvelteSyntax.Pkg15Components01.slash_eof_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.slash_eof_code

/-- info: 'SvelteSyntax.Pkg15Components01.start_eof_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.start_eof_code

/-- info: 'SvelteSyntax.Pkg15Components01.verdict_here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.verdict_here

/-- info: 'SvelteSyntax.Pkg15Components01.unclosed_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.unclosed_code

/-- info: 'SvelteSyntax.Pkg15Components01.unclosed_block_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.unclosed_block_code

/-- info: 'SvelteSyntax.Pkg15Components01.slash_picks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.slash_picks

/-- info: 'SvelteSyntax.Pkg15Components01.slash_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.slash_comp

/-- info: 'SvelteSyntax.Pkg15Components01.slash_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.slash_own

/-- info: 'SvelteSyntax.Pkg15Components01.slash_closedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.slash_closedBy

/-- info: 'SvelteSyntax.Pkg15Components01.AtEnd.lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.AtEnd.lit

/-- info: 'SvelteSyntax.Pkg15Components01.slash_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.slash_names

/-- info: 'SvelteSyntax.Pkg15Components01.AtEnd.node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.AtEnd.node

/-- info: 'SvelteSyntax.Pkg15Components01.AtEnd.iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.AtEnd.iter

/-- info: 'SvelteSyntax.Pkg15Components01.AtEnd.noEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.AtEnd.noEnd

/-- info: 'SvelteSyntax.Pkg15Components01.pick' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.pick

/-- info: 'SvelteSyntax.Pkg15Components01.AtEnd.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.AtEnd.regular

/-- info: 'SvelteSyntax.Pkg15Components01.Omitted.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Omitted.le

/-- info: 'SvelteSyntax.Pkg15Components01.Left.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Left.le

/-- info: 'SvelteSyntax.Pkg15Components01.AtEnd.star_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.AtEnd.star_left

/-- info: 'SvelteSyntax.Pkg15Components01.slash_code_ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.slash_code_ts

/-- info: 'SvelteSyntax.Pkg15Components01.slash_code_js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.slash_code_js

/-- info: 'SvelteSyntax.Pkg15Components01.slash_no_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.slash_no_match

/-- info: 'SvelteSyntax.Pkg15Components01.endTag_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.endTag_other

/-- info: 'SvelteSyntax.Pkg15Components01.mismatched_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.mismatched_other

/-- info: 'SvelteSyntax.Pkg15Components01.atEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.atEnd

/-- info: 'SvelteSyntax.Pkg15Components01.good_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.good_end

/-- info: 'SvelteSyntax.Pkg15Components01.end_tag_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.end_tag_rejected

/-- info: 'SvelteSyntax.Pkg15Components01.Rejected.end_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Rejected.end_code

/-- info: 'SvelteSyntax.Pkg15Components01.OpenComponent.at_' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.OpenComponent.at_

/-- info: 'SvelteSyntax.Pkg15Components01.component_end_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.component_end_tag

/-- info: 'SvelteSyntax.Pkg15Components01.component_end_tag_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.component_end_tag_other

/-- info: 'SvelteSyntax.Pkg15Components01.component_end_tag_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.component_end_tag_component

/-- info: 'SvelteSyntax.Pkg15Components01.component_end_tag_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.component_end_tag_far

/-- info: 'SvelteSyntax.Pkg15Components01.end_tag_in_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.end_tag_in_block

/-- info: 'SvelteSyntax.Pkg15Components01.component_end_tag_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.component_end_tag_open

/-- info: 'SvelteSyntax.Pkg15Components01.end_tag_in_block_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.end_tag_in_block_open

/-- info: 'SvelteSyntax.Pkg15Components01.component_end_tag_malformed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.component_end_tag_malformed

/-- info: 'SvelteSyntax.Pkg15Components01.component_ends_itself' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.component_ends_itself

/-- info: 'SvelteSyntax.Pkg15Components01.component_closes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.component_closes

/-- info: 'SvelteSyntax.Pkg15Components01.component_unclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.component_unclosed

/-- info: 'SvelteSyntax.Pkg15Components01.component_unclosed_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.component_unclosed_block

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.cm_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.cm_other

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.cmA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.cmA

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.exL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.exL

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.cmL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.cmL

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.cmMatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.cmMatch

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.start_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.start_far

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.start_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.start_quiet

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.openF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.openF

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.endS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.endS

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.leftB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.leftB

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.nodeMatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.nodeMatch

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.piece_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.piece_far

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.piece_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.piece_quiet

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.lits_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.lits_some

/-- info: 'SvelteSyntax.Pkg15Components01.Examples.notClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg15Components01.Examples.notClosed
