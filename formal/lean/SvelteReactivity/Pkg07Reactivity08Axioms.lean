/-
  Annex D.1, package 07-reactivity-08: the axioms of every theorem of the `Pkg07Reactivity08` modules. Only
  `propext`, `Classical.choice` and `Quot.sound` are allowed (formal/lean/README.md).
-/
import SvelteReactivity.Pkg07Reactivity08Origin
import SvelteReactivity.Pkg07Reactivity08Frame
import SvelteReactivity.Pkg07Reactivity08Reqs
import SvelteReactivity.Pkg07Reactivity08Equality
import SvelteReactivity.Pkg07Reactivity08Command
import SvelteReactivity.Pkg07Reactivity08Examples

/-- info: 'SvelteReactivity.Pkg07Reactivity08.closed_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.closed_append

/-- info: 'SvelteReactivity.Pkg07Reactivity08.ReadAt.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.ReadAt.left

/-- info: 'SvelteReactivity.Pkg07Reactivity08.ReadAt.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.ReadAt.right

/-- info: 'SvelteReactivity.Pkg07Reactivity08.ReadIn.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.ReadIn.left

/-- info: 'SvelteReactivity.Pkg07Reactivity08.ReadIn.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.ReadIn.right

/-- info: 'SvelteReactivity.Pkg07Reactivity08.ReadAt.enter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.ReadAt.enter

/-- info: 'SvelteReactivity.Pkg07Reactivity08.J.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.J.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity08.JE.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.JE.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity08.JE.quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.JE.quiet

/-- info: 'SvelteReactivity.Pkg07Reactivity08.JE.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.JE.same

/-- info: 'SvelteReactivity.Pkg07Reactivity08.closed_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.closed_one

/-- info: 'SvelteReactivity.Pkg07Reactivity08.JE.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.JE.one

/-- info: 'SvelteReactivity.Pkg07Reactivity08.JE.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.JE.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity08.JE.emit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.JE.emit

/-- info: 'SvelteReactivity.Pkg07Reactivity08.deps_setE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.deps_setE

/-- info: 'SvelteReactivity.Pkg07Reactivity08.j_note' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.j_note

/-- info: 'SvelteReactivity.Pkg07Reactivity08.j_newDer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.j_newDer

/-- info: 'SvelteReactivity.Pkg07Reactivity08.j_newEff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.j_newEff

/-- info: 'SvelteReactivity.Pkg07Reactivity08.j_startWork' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.j_startWork

/-- info: 'SvelteReactivity.Pkg07Reactivity08.j_endWork' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.j_endWork

/-- info: 'SvelteReactivity.Pkg07Reactivity08.JE.exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.JE.exec

/-- info: 'SvelteReactivity.Pkg07Reactivity08.j_then' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.j_then

/-- info: 'SvelteReactivity.Pkg07Reactivity08.evalD_j' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.evalD_j

/-- info: 'SvelteReactivity.Pkg07Reactivity08.runF_j' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.runF_j

/-- info: 'SvelteReactivity.Pkg07Reactivity08.exec_j' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.exec_j

/-- info: 'SvelteReactivity.Pkg07Reactivity08.body_j' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.body_j

/-- info: 'SvelteReactivity.Pkg07Reactivity08.go_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.go_j

/-- info: 'SvelteReactivity.Pkg07Reactivity08.hostCall_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.hostCall_j

/-- info: 'SvelteReactivity.Pkg07Reactivity08.step_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.step_j

/-- info: 'SvelteReactivity.Pkg07Reactivity08.reach_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.reach_j

/-- info: 'SvelteReactivity.Pkg07Reactivity08.on_src' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.on_src

/-- info: 'SvelteReactivity.Pkg07Reactivity08.on_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.on_congr

/-- info: 'SvelteReactivity.Pkg07Reactivity08.dp_fresh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.dp_fresh

/-- info: 'SvelteReactivity.Pkg07Reactivity08.K.on' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.K.on

/-- info: 'SvelteReactivity.Pkg07Reactivity08.K.fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.K.fresh

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Kept.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Kept.split

/-- info: 'SvelteReactivity.Pkg07Reactivity08.K.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.K.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity08.K.weak' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.K.weak

/-- info: 'SvelteReactivity.Pkg07Reactivity08.K.drop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.K.drop

/-- info: 'SvelteReactivity.Pkg07Reactivity08.K.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.K.same

/-- info: 'SvelteReactivity.Pkg07Reactivity08.K.of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.K.of_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity08.K.write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.K.write

/-- info: 'SvelteReactivity.Pkg07Reactivity08.K.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.K.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity08.K.emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.K.emit

/-- info: 'SvelteReactivity.Pkg07Reactivity08.K.setE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.K.setE

/-- info: 'SvelteReactivity.Pkg07Reactivity08.effs_newEff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.effs_newEff

/-- info: 'SvelteReactivity.Pkg07Reactivity08.k_newEff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.k_newEff

/-- info: 'SvelteReactivity.Pkg07Reactivity08.k_beginE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.k_beginE

/-- info: 'SvelteReactivity.Pkg07Reactivity08.k_endE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.k_endE

/-- info: 'SvelteReactivity.Pkg07Reactivity08.K.close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.K.close

/-- info: 'SvelteReactivity.Pkg07Reactivity08.k_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.k_then

/-- info: 'SvelteReactivity.Pkg07Reactivity08.k_startWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.k_startWork

/-- info: 'SvelteReactivity.Pkg07Reactivity08.exec_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.exec_k

/-- info: 'SvelteReactivity.Pkg07Reactivity08.update_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.update_k

/-- info: 'SvelteReactivity.Pkg07Reactivity08.body_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.body_k

/-- info: 'SvelteReactivity.Pkg07Reactivity08.go_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.go_k

/-- info: 'SvelteReactivity.Pkg07Reactivity08.uses_kept' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.uses_kept

/-- info: 'SvelteReactivity.Pkg07Reactivity08.inner_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.inner_unique

/-- info: 'SvelteReactivity.Pkg07Reactivity08.inner_tracking' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.inner_tracking

/-- info: 'SvelteReactivity.Pkg07Reactivity08.read_invisible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.read_invisible

/-- info: 'SvelteReactivity.Pkg07Reactivity08.dependency_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.dependency_origin

/-- info: 'SvelteReactivity.Pkg07Reactivity08.no_reaction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.no_reaction

/-- info: 'SvelteReactivity.Pkg07Reactivity08.not_reaction_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.not_reaction_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity08.untracked_records_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.untracked_records_nothing

/-- info: 'SvelteReactivity.Pkg07Reactivity08.untracked_places' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.untracked_places

/-- info: 'SvelteReactivity.Pkg07Reactivity08.untracked_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.untracked_derived

/-- info: 'SvelteReactivity.Pkg07Reactivity08.evaluation_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.evaluation_deps

/-- info: 'SvelteReactivity.Pkg07Reactivity08.untrack_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.untrack_once

/-- info: 'SvelteReactivity.Pkg07Reactivity08.untrack_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.untrack_result

/-- info: 'SvelteReactivity.Pkg07Reactivity08.untrack_restores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.untrack_restores

/-- info: 'SvelteReactivity.Pkg07Reactivity08.nested_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.nested_inner

/-- info: 'SvelteReactivity.Pkg07Reactivity08.nested_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.nested_log

/-- info: 'SvelteReactivity.Pkg07Reactivity08.stateExt_untrack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.stateExt_untrack

/-- info: 'SvelteReactivity.Pkg07Reactivity08.stateExt_nested' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.stateExt_nested

/-- info: 'SvelteReactivity.Pkg07Reactivity08.not_fresh_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.not_fresh_after

/-- info: 'SvelteReactivity.Pkg07Reactivity08.write_reaches_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.write_reaches_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity08.K.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.K.inv

/-- info: 'SvelteReactivity.Pkg07Reactivity08.untracked_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.untracked_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity08.untracked_inv_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.untracked_inv_derived

/-- info: 'SvelteReactivity.Pkg07Reactivity08.hostCall_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.hostCall_k

/-- info: 'SvelteReactivity.Pkg07Reactivity08.callback_no_rerun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.callback_no_rerun

/-- info: 'SvelteReactivity.Pkg07Reactivity08.equal_write' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.equal_write

/-- info: 'SvelteReactivity.Pkg07Reactivity08.unequal_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.unequal_write

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.stored_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.stored_quiet

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.assign_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.assign_grows

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.vop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.vop_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.runV_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.runV_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.VReach.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.VReach.inv

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.proxify_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.proxify_run

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.assignVar_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.assignVar_state

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.stored_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.stored_cases

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.same_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.same_write

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.same_write_unobservable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.same_write_unobservable

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.same_write_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.same_write_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.same_override' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.same_override

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.other_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.other_write

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.plain_object_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.plain_object_changes

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.derived_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.derived_equality

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.nan_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.nan_write

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Equality.nan_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Equality.nan_derived

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Examples.reachA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Examples.reachA

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Examples.innerA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Examples.innerA

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Examples.deps_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Examples.deps_cases

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Examples.freshA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Examples.freshA

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Examples.keptA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Examples.keptA

/-- info: 'SvelteReactivity.Pkg07Reactivity08.Examples.start_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity08.Examples.start_reach
