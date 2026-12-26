/-
  Annex D.4 (SvelteSyntax): axiom audit of the work package 01-source-text-08 (`Pkg01SourceText08*.lean`), in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file order.
-/
import SvelteSyntax.Pkg01SourceText08Regex
import SvelteSyntax.Pkg01SourceText08Shape
import SvelteSyntax.Pkg01SourceText08Search
import SvelteSyntax.Pkg01SourceText08
import SvelteSyntax.Pkg01SourceText08Bom
import SvelteSyntax.Pkg01SourceText08Command
import SvelteSyntax.Pkg01SourceText08Examples

/-- info: 'SvelteSyntax.Pkg01SourceText08.at_rest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.at_rest

/-- info: 'SvelteSyntax.Pkg01SourceText08.at_at' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.at_at

/-- info: 'SvelteSyntax.Pkg01SourceText08.at_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.at_self

/-- info: 'SvelteSyntax.Pkg01SourceText08.at_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.at_one

/-- info: 'SvelteSyntax.Pkg01SourceText08.is_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.is_congr

/-- info: 'SvelteSyntax.Pkg01SourceText08.run_seq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.run_seq

/-- info: 'SvelteSyntax.Pkg01SourceText08.run_alt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.run_alt

/-- info: 'SvelteSyntax.Pkg01SourceText08.run_cls' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.run_cls

/-- info: 'SvelteSyntax.Pkg01SourceText08.is_seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.is_seq

/-- info: 'SvelteSyntax.Pkg01SourceText08.is_alt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.is_alt

/-- info: 'SvelteSyntax.Pkg01SourceText08.is_eat1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.is_eat1

/-- info: 'SvelteSyntax.Pkg01SourceText08.eat_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.eat_cons

/-- info: 'SvelteSyntax.Pkg01SourceText08.flatMap_eat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.flatMap_eat

/-- info: 'SvelteSyntax.Pkg01SourceText08.is_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.is_lit

/-- info: 'SvelteSyntax.Pkg01SourceText08.greedy_cls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.greedy_cls

/-- info: 'SvelteSyntax.Pkg01SourceText08.is_star_cls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.is_star_cls

/-- info: 'SvelteSyntax.Pkg01SourceText08.is_plus_cls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.is_plus_cls

/-- info: 'SvelteSyntax.Pkg01SourceText08.is_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.is_attr

/-- info: 'SvelteSyntax.Pkg01SourceText08.many_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.many_length

/-- info: 'SvelteSyntax.Pkg01SourceText08.many1_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.many1_length

/-- info: 'SvelteSyntax.Pkg01SourceText08.eat_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.eat_length

/-- info: 'SvelteSyntax.Pkg01SourceText08.tsAttr_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.tsAttr_length

/-- info: 'SvelteSyntax.Pkg01SourceText08.greedy_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.greedy_attr

/-- info: 'SvelteSyntax.Pkg01SourceText08.is_star_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.is_star_attr

/-- info: 'SvelteSyntax.Pkg01SourceText08.tsLang_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.tsLang_eq

/-- info: 'SvelteSyntax.Pkg01SourceText08.isPrefixOf_eat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.isPrefixOf_eat

/-- info: 'SvelteSyntax.Pkg01SourceText08.run_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.run_rest

/-- info: 'SvelteSyntax.Pkg01SourceText08.two_seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.two_seq

/-- info: 'SvelteSyntax.Pkg01SourceText08.two_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.two_lit

/-- info: 'SvelteSyntax.Pkg01SourceText08.two_lang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.two_lang

/-- info: 'SvelteSyntax.Pkg01SourceText08.run_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.run_script

/-- info: 'SvelteSyntax.Pkg01SourceText08.reluctant_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.reluctant_any

/-- info: 'SvelteSyntax.Pkg01SourceText08.run_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.run_comment

/-- info: 'SvelteSyntax.Pkg01SourceText08.comment_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.comment_length

/-- info: 'SvelteSyntax.Pkg01SourceText08.captured_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.captured_start

/-- info: 'SvelteSyntax.Pkg01SourceText08.matchAt_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.matchAt_comment

/-- info: 'SvelteSyntax.Pkg01SourceText08.matchAt_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.matchAt_script

/-- info: 'SvelteSyntax.Pkg01SourceText08.isTsFrom_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.isTsFrom_step

/-- info: 'SvelteSyntax.Pkg01SourceText08.isTsFrom_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.isTsFrom_enough

/-- info: 'SvelteSyntax.Pkg01SourceText08.isTs_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.isTs_step

/-- info: 'SvelteSyntax.Pkg01SourceText08.greedy_rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.greedy_rest

/-- info: 'SvelteSyntax.Pkg01SourceText08.reluctant_rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.reluctant_rest

/-- info: 'SvelteSyntax.Pkg01SourceText08.run_rest_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.run_rest_le

/-- info: 'SvelteSyntax.Pkg01SourceText08.run_script_shorter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.run_script_shorter

/-- info: 'SvelteSyntax.Pkg01SourceText08.detect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.detect_eq

/-- info: 'SvelteSyntax.Pkg01SourceText08.isTs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.isTs_eq

/-- info: 'SvelteSyntax.Pkg01SourceText08.many_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.many_split

/-- info: 'SvelteSyntax.Pkg01SourceText08.split_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.split_run

/-- info: 'SvelteSyntax.Pkg01SourceText08.head_flatMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.head_flatMap

/-- info: 'SvelteSyntax.Pkg01SourceText08.gt_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.gt_tail

/-- info: 'SvelteSyntax.Pkg01SourceText08.close_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.close_head

/-- info: 'SvelteSyntax.Pkg01SourceText08.tail_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.tail_head

/-- info: 'SvelteSyntax.Pkg01SourceText08.tsLang_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.tsLang_iff

/-- info: 'SvelteSyntax.Pkg01SourceText08.LangValue.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.LangValue.unique

/-- info: 'SvelteSyntax.Pkg01SourceText08.tsLang_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.tsLang_nil

/-- info: 'SvelteSyntax.Pkg01SourceText08.langs_open' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.langs_open

/-- info: 'SvelteSyntax.Pkg01SourceText08.langs_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.langs_nil

/-- info: 'SvelteSyntax.Pkg01SourceText08.captured_open' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.captured_open

/-- info: 'SvelteSyntax.Pkg01SourceText08.ws_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.ws_head

/-- info: 'SvelteSyntax.Pkg01SourceText08.dropWhile_part' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.dropWhile_part

/-- info: 'SvelteSyntax.Pkg01SourceText08.many_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.many_last

/-- info: 'SvelteSyntax.Pkg01SourceText08.captured_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.captured_last

/-- info: 'SvelteSyntax.Pkg01SourceText08.tsAttrs_suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.tsAttrs_suffix

/-- info: 'SvelteSyntax.Pkg01SourceText08.captured_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.captured_spec

/-- info: 'SvelteSyntax.Pkg01SourceText08.Valued.head' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.Valued.head

/-- info: 'SvelteSyntax.Pkg01SourceText08.run_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.run_unique

/-- info: 'SvelteSyntax.Pkg01SourceText08.tsAttr_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.tsAttr_first

/-- info: 'SvelteSyntax.Pkg01SourceText08.captured_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.captured_chain

/-- info: 'SvelteSyntax.Pkg01SourceText08.Closed.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.Closed.right

/-- info: 'SvelteSyntax.Pkg01SourceText08.Closed.of_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.Closed.of_none

/-- info: 'SvelteSyntax.Pkg01SourceText08.cut_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.cut_gt

/-- info: 'SvelteSyntax.Pkg01SourceText08.tsAttr_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.tsAttr_closed

/-- info: 'SvelteSyntax.Pkg01SourceText08.tsAttrs_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.tsAttrs_closed

/-- info: 'SvelteSyntax.Pkg01SourceText08.captured_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.captured_nil

/-- info: 'SvelteSyntax.Pkg01SourceText08.captured_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.captured_none

/-- info: 'SvelteSyntax.Pkg01SourceText08.NoLang.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.NoLang.right

/-- info: 'SvelteSyntax.Pkg01SourceText08.NoLang.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.NoLang.cons

/-- info: 'SvelteSyntax.Pkg01SourceText08.no_space_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.no_space_value

/-- info: 'SvelteSyntax.Pkg01SourceText08.captured_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.captured_space

/-- info: 'SvelteSyntax.Pkg01SourceText08.Closed.ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.Closed.ws

/-- info: 'SvelteSyntax.Pkg01SourceText08.NoLang.ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.NoLang.ws

/-- info: 'SvelteSyntax.Pkg01SourceText08.lang_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.lang_once

/-- info: 'SvelteSyntax.Pkg01SourceText08.comment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.comment_iff

/-- info: 'SvelteSyntax.Pkg01SourceText08.comment_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.comment_of

/-- info: 'SvelteSyntax.Pkg01SourceText08.comment_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.comment_none

/-- info: 'SvelteSyntax.Pkg01SourceText08.captured_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.captured_comment

/-- info: 'SvelteSyntax.Pkg01SourceText08.Decides.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.Decides.unique

/-- info: 'SvelteSyntax.Pkg01SourceText08.decides_isTs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.decides_isTs

/-- info: 'SvelteSyntax.Pkg01SourceText08.isTs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.isTs_iff

/-- info: 'SvelteSyntax.Pkg01SourceText08.isTs_skip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.isTs_skip

/-- info: 'SvelteSyntax.Pkg01SourceText08.isTs_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.isTs_other

/-- info: 'SvelteSyntax.Pkg01SourceText08.isTs_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.isTs_others

/-- info: 'SvelteSyntax.Pkg01SourceText08.isTs_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.isTs_script

/-- info: 'SvelteSyntax.Pkg01SourceText08.fresh_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.fresh_split

/-- info: 'SvelteSyntax.Pkg01SourceText08.Passes.isTs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.Passes.isTs

/-- info: 'SvelteSyntax.Pkg01SourceText08.Passes.plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.Passes.plain

/-- info: 'SvelteSyntax.Pkg01SourceText08.Written.value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.Written.value

/-- info: 'SvelteSyntax.Pkg01SourceText08.isWs_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.isWs_gt

/-- info: 'SvelteSyntax.Pkg01SourceText08.quoted_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.quoted_gt

/-- info: 'SvelteSyntax.Pkg01SourceText08.tsAttr_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.tsAttr_written

/-- info: 'SvelteSyntax.Pkg01SourceText08.NoLang.none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.NoLang.none

/-- info: 'SvelteSyntax.Pkg01SourceText08.LangTag.captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.LangTag.captured

/-- info: 'SvelteSyntax.Pkg01SourceText08.parsed_as' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.parsed_as

/-- info: 'SvelteSyntax.Pkg01SourceText08.parsed_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.parsed_of

/-- info: 'SvelteSyntax.Pkg01SourceText08.ParsedAs.typescript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.ParsedAs.typescript

/-- info: 'SvelteSyntax.Pkg01SourceText08.ParsedAs.javascript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.ParsedAs.javascript

/-- info: 'SvelteSyntax.Pkg01SourceText08.tag_fresh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.tag_fresh

/-- info: 'SvelteSyntax.Pkg01SourceText08.isTs_captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.isTs_captured

/-- info: 'SvelteSyntax.Pkg01SourceText08.first_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.first_decides

/-- info: 'SvelteSyntax.Pkg01SourceText08.ts_value' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.ts_value

/-- info: 'SvelteSyntax.Pkg01SourceText08.decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.decided

/-- info: 'SvelteSyntax.Pkg01SourceText08.lang_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.lang_attribute

/-- info: 'SvelteSyntax.Pkg01SourceText08.first_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.first_match

/-- info: 'SvelteSyntax.Pkg01SourceText08.first_match_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.first_match_iff

/-- info: 'SvelteSyntax.Pkg01SourceText08.other_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.other_value

/-- info: 'SvelteSyntax.Pkg01SourceText08.ts_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.ts_text

/-- info: 'SvelteSyntax.Pkg01SourceText08.no_ts_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.no_ts_value

/-- info: 'SvelteSyntax.Pkg01SourceText08.comment_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.comment_ignored

/-- info: 'SvelteSyntax.Pkg01SourceText08.raw_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.raw_text

/-- info: 'SvelteSyntax.Pkg01SourceText08.no_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.no_space

/-- info: 'SvelteSyntax.Pkg01SourceText08.case_sensitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.case_sensitive

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_leading

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_once

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_kept_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_kept_iff

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_ordinary' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_ordinary

/-- info: 'SvelteSyntax.Pkg01SourceText08.namedRef_fold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.namedRef_fold

/-- info: 'SvelteSyntax.Pkg01SourceText08.prefix_cut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.prefix_cut

/-- info: 'SvelteSyntax.Pkg01SourceText08.readable_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.readable_cut

/-- info: 'SvelteSyntax.Pkg01SourceText08.reference_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.reference_cut

/-- info: 'SvelteSyntax.Pkg01SourceText08.decode_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.decode_ordinary

/-- info: 'SvelteSyntax.Pkg01SourceText08.names_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.names_ordinary

/-- info: 'SvelteSyntax.Pkg01SourceText08.cpsToString_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.cpsToString_append

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_in_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_in_text

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_begins_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_begins_text

/-- info: 'SvelteSyntax.Pkg01SourceText08.items_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.items_cover

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_top

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_second

/-- info: 'SvelteSyntax.Pkg01SourceText08.tiles_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.tiles_cover

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_in_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_in_list

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_inside

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_element

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_not_elsewhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_not_elsewhere

/-- info: 'SvelteSyntax.Pkg01SourceText08.parsers_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.parsers_sound

/-- info: 'SvelteSyntax.Pkg01SourceText08.plainText_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.plainText_append

/-- info: 'SvelteSyntax.Pkg01SourceText08.plainText_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.plainText_passes

/-- info: 'SvelteSyntax.Pkg01SourceText08.noLang_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.noLang_sound

/-- info: 'SvelteSyntax.Pkg01SourceText08.noEnd_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.noEnd_sound

/-- info: 'SvelteSyntax.Pkg01SourceText08.closed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.closed_sound

/-- info: 'SvelteSyntax.Pkg01SourceText08.ws_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.ws_of

/-- info: 'SvelteSyntax.Pkg01SourceText08.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.before

/-- info: 'SvelteSyntax.Pkg01SourceText08.before_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.before_context

/-- info: 'SvelteSyntax.Pkg01SourceText08.double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.double

/-- info: 'SvelteSyntax.Pkg01SourceText08.generics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.generics

/-- info: 'SvelteSyntax.Pkg01SourceText08.notes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.notes

/-- info: 'SvelteSyntax.Pkg01SourceText08.programs_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.programs_sound

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_front

/-- info: 'SvelteSyntax.Pkg01SourceText08.bom_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg01SourceText08.bom_nested
