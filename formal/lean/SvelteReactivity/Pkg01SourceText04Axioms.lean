/-
  Annex D.1 (SvelteReactivity): axiom audit of the package 01-source-text-04, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  the modules `Pkg01SourceText04*.lean` is listed here, module by module, in file order.
-/

import SvelteReactivity.Pkg01SourceText04Command
import SvelteReactivity.Pkg01SourceText04Examples

/-- info: 'SvelteReactivity.Pkg01SourceText04.module_evaluates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.module_evaluates

/-- info: 'SvelteReactivity.Pkg01SourceText04.module_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.module_once

/-- info: 'SvelteReactivity.Pkg01SourceText04.label_in_order' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.label_in_order

/-- info: 'SvelteReactivity.Pkg01SourceText04.microtasks_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.microtasks_add

/-- info: 'SvelteReactivity.Pkg01SourceText04.settled_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.settled_append

/-- info: 'SvelteReactivity.Pkg01SourceText04.runs_now' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.runs_now

/-- info: 'SvelteReactivity.Pkg01SourceText04.runs_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.runs_bind

/-- info: 'SvelteReactivity.Pkg01SourceText04.runs_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.runs_congr

/-- info: 'SvelteReactivity.Pkg01SourceText04.runs_andThen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.runs_andThen

/-- info: 'SvelteReactivity.Pkg01SourceText04.runs_handle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.runs_handle

/-- info: 'SvelteReactivity.Pkg01SourceText04.task_turn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.task_turn

/-- info: 'SvelteReactivity.Pkg01SourceText04.runs_turn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.runs_turn

/-- info: 'SvelteReactivity.Pkg01SourceText04.runs_for' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.runs_for

/-- info: 'SvelteReactivity.Pkg01SourceText04.comp_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.comp_runs

/-- info: 'SvelteReactivity.Pkg01SourceText04.await_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.await_order

/-- info: 'SvelteReactivity.Pkg01SourceText04.await_pending' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.await_pending

/-- info: 'SvelteReactivity.Pkg01SourceText04.Cmd.start_settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg01SourceText04.Cmd.start_settled
