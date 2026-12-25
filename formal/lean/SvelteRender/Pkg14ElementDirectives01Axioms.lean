/-
  Annex D.6 (SvelteRender): axiom audit of the package 14-element-directives-01, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg14ElementDirectives01.lean`,
  `Pkg14ElementDirectives01Trace.lean`,
  `Pkg14ElementDirectives01Examples.lean`
  is listed here, in file order.
-/

import SvelteRender.Pkg14ElementDirectives01
import SvelteRender.Pkg14ElementDirectives01Trace
import SvelteRender.Pkg14ElementDirectives01Examples

/-- info: 'SvelteRender.Pkg14ElementDirectives01.evalSeq_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.evalSeq_last

/-- info: 'SvelteRender.Pkg14ElementDirectives01.seq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.seq_value

/-- info: 'SvelteRender.Pkg14ElementDirectives01.seq_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.seq_throws

/-- info: 'SvelteRender.Pkg14ElementDirectives01.splitName_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.splitName_first

/-- info: 'SvelteRender.Pkg14ElementDirectives01.use_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.use_sequence

/-- info: 'SvelteRender.Pkg14ElementDirectives01.attach_sequence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.attach_sequence

/-- info: 'SvelteRender.Pkg14ElementDirectives01.avalOf_single' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.avalOf_single

/-- info: 'SvelteRender.Pkg14ElementDirectives01.class_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.class_sequence

/-- info: 'SvelteRender.Pkg14ElementDirectives01.style_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.style_sequence

/-- info: 'SvelteRender.Pkg14ElementDirectives01.findIdx_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.findIdx_read

/-- info: 'SvelteRender.Pkg14ElementDirectives01.action_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.action_reads

/-- info: 'SvelteRender.Pkg14ElementDirectives01.find_valBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.find_valBinds

/-- info: 'SvelteRender.Pkg14ElementDirectives01.action_innermost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.action_innermost

/-- info: 'SvelteRender.Pkg14ElementDirectives01.each_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.each_action

/-- info: 'SvelteRender.Pkg14ElementDirectives01.snippet_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.snippet_action

/-- info: 'SvelteRender.Pkg14ElementDirectives01.constBinds_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.constBinds_ext

/-- info: 'SvelteRender.Pkg14ElementDirectives01.constBinds_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.constBinds_append

/-- info: 'SvelteRender.Pkg14ElementDirectives01.const_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.const_action

/-- info: 'SvelteRender.Pkg14ElementDirectives01.splitCommas_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.splitCommas_ne

/-- info: 'SvelteRender.Pkg14ElementDirectives01.splitCommas_pieces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.splitCommas_pieces

/-- info: 'SvelteRender.Pkg14ElementDirectives01.operands_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.operands_self

/-- info: 'SvelteRender.Pkg14ElementDirectives01.evalOps_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.evalOps_seq

/-- info: 'SvelteRender.Pkg14ElementDirectives01.traceLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.traceLaw

/-- info: 'SvelteRender.Pkg14ElementDirectives01.Examples.shape_xy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg14ElementDirectives01.Examples.shape_xy
