/-
  Annex D.4 (SvelteSyntax): axiom audit of the failures that the run of a source text records
  (`RowsFailures.lean`), in the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the
  build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of `RowsFailures.lean` and of `RowsAst.lean` is
  listed here, in file order.
-/

import SvelteSyntax.RowsFailures
import SvelteSyntax.RowsAst

/-- info: 'SvelteSyntax.RowsFail.Chain.frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.Chain.frames

/-- info: 'SvelteSyntax.RowsFail.litFailAt_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.litFailAt_first

/-- info: 'SvelteSyntax.RowsFail.TermFail.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.TermFail.le

/-- info: 'SvelteSyntax.RowsFail.inv_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.inv_add

/-- info: 'SvelteSyntax.RowsFail.fails_addDecl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.fails_addDecl

/-- info: 'SvelteSyntax.RowsFail.fails_addLook' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.fails_addLook

/-- info: 'SvelteSyntax.RowsFail.inv_of_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.inv_of_eq

/-- info: 'SvelteSyntax.RowsFail.add_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.add_far

/-- info: 'SvelteSyntax.RowsFail.wf_of_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.wf_of_eq

/-- info: 'SvelteSyntax.RowsFail.traceLStar_look' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.traceLStar_look

/-- info: 'SvelteSyntax.RowsFail.traceL_look' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.traceL_look

/-- info: 'SvelteSyntax.RowsFail.traceL_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.traceL_match

/-- info: 'SvelteSyntax.RowsFail.traceLStar_inv' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.traceLStar_inv

/-- info: 'SvelteSyntax.RowsFail.traceL_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.traceL_inv

/-- info: 'SvelteSyntax.RowsFail.traceLStar_far' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.traceLStar_far

/-- info: 'SvelteSyntax.RowsFail.traceL_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.traceL_far

/-- info: 'SvelteSyntax.RowsFail.runL_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.runL_recorded

/-- info: 'SvelteSyntax.RowsFail.runL_stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.runL_stack

/-- info: 'SvelteSyntax.RowsFail.runL_farthest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.runL_farthest

/-- info: 'SvelteSyntax.RowsFail.runL_pos_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.runL_pos_max

/-- info: 'SvelteSyntax.RowsFail.syntaxErrorInt_cont_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsFail.syntaxErrorInt_cont_recorded

/-- info: 'SvelteSyntax.RowsAst.astCore_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.RowsAst.astCore_error_iff
