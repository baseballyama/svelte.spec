/-
  Annex D.1 (SvelteReactivity): axiom audit of the package 01-source-text-02, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  the modules `Pkg01SourceText02Labels*.lean` is listed here, module by module, in file order.
-/

import SvelteReactivity.Pkg01SourceText02LabelsExamples

/-- info: 'SvelteReactivity.Pkg01SourceText02.Kept.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.Kept.refl

/-- info: 'SvelteReactivity.Pkg01SourceText02.Kept.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.Kept.trans

/-- info: 'SvelteReactivity.Pkg01SourceText02.Untracked.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.Untracked.keep

/-- info: 'SvelteReactivity.Pkg01SourceText02.affected_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.affected_nil

/-- info: 'SvelteReactivity.Pkg01SourceText02.markAll_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.markAll_nil

/-- info: 'SvelteReactivity.Pkg01SourceText02.tracksTop_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.tracksTop_cons

/-- info: 'SvelteReactivity.Pkg01SourceText02.readE_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.readE_cell

/-- info: 'SvelteReactivity.Pkg01SourceText02.wr_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.wr_plain

/-- info: 'SvelteReactivity.Pkg01SourceText02.fset_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.fset_env

/-- info: 'SvelteReactivity.Pkg01SourceText02.go_readX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.go_readX

/-- info: 'SvelteReactivity.Pkg01SourceText02.go_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.go_comp

/-- info: 'SvelteReactivity.Pkg01SourceText02.Script.Ordinary.own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.Script.Ordinary.own

/-- info: 'SvelteReactivity.Pkg01SourceText02.Script.Ordinary.react' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.Script.Ordinary.react

/-- info: 'SvelteReactivity.Pkg01SourceText02.idle_init' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.idle_init

/-- info: 'SvelteReactivity.Pkg01SourceText02.mount_evaluates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.mount_evaluates

/-- info: 'SvelteReactivity.Pkg01SourceText02.later_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.later_step

/-- info: 'SvelteReactivity.Pkg01SourceText02.labels_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.labels_once

/-- info: 'SvelteReactivity.Pkg01SourceText02.script_runs_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.script_runs_once

/-- info: 'SvelteReactivity.Pkg01SourceText02.label_is_body' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.label_is_body

/-- info: 'SvelteReactivity.Pkg01SourceText02.Cmd.ordinaryB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Pkg01SourceText02.Cmd.ordinaryB_iff
