/-
  Annex D.1, package 07-reactivity-09: the axioms of every theorem of the `Pkg07Reactivity09` modules. Only
  `propext`, `Classical.choice` and `Quot.sound` are allowed (formal/lean/README.md).
-/
import SvelteReactivity.Pkg07Reactivity09Machine
import SvelteReactivity.Pkg07Reactivity09Steps
import SvelteReactivity.Pkg07Reactivity09Inv
import SvelteReactivity.Pkg07Reactivity09Vers
import SvelteReactivity.Pkg07Reactivity09Check
import SvelteReactivity.Pkg07Reactivity09Owned
import SvelteReactivity.Pkg07Reactivity09Rerun
import SvelteReactivity.Pkg07Reactivity09Reqs
import SvelteReactivity.Pkg07Reactivity09Command
import SvelteReactivity.Pkg07Reactivity09Examples

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Step.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Step.one

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Steps.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Steps.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Step.up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Step.up

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Steps.up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Steps.up

/-- info: 'SvelteReactivity.Pkg07Reactivity09.andThen_steps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.andThen_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity09.next_steps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.next_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity09.run_steps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.run_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity09.body_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.body_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity09.go_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.go_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Shape.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Shape.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity09.pass_key' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.pass_key

/-- info: 'SvelteReactivity.Pkg07Reactivity09.ownS_shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.ownS_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.record_shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.record_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.noteWrite_shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.noteWrite_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.wr_shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.wr_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.attach_shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.attach_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.drop_shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.drop_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.settle_shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.settle_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.endD_shape' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.endD_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.endE_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.endE_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.andThen_shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.andThen_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.next_shape' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.next_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.body_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.body_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.go_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.go_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Shape.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Shape.nil

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Shape.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Shape.cons

/-- info: 'SvelteReactivity.Pkg07Reactivity09.core_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.core_mem

/-- info: 'SvelteReactivity.Pkg07Reactivity09.core_ids' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.core_ids

/-- info: 'SvelteReactivity.Pkg07Reactivity09.has_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.has_mono

/-- info: 'SvelteReactivity.Pkg07Reactivity09.InvL.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.InvL.keep

/-- info: 'SvelteReactivity.Pkg07Reactivity09.hasSig_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.hasSig_append

/-- info: 'SvelteReactivity.Pkg07Reactivity09.hasSig_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.hasSig_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity09.InvL.ownS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.InvL.ownS

/-- info: 'SvelteReactivity.Pkg07Reactivity09.InvL.record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.InvL.record

/-- info: 'SvelteReactivity.Pkg07Reactivity09.InvL.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.InvL.push

/-- info: 'SvelteReactivity.Pkg07Reactivity09.InvL.pop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.InvL.pop

/-- info: 'SvelteReactivity.Pkg07Reactivity09.pass_core' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.pass_core

/-- info: 'SvelteReactivity.Pkg07Reactivity09.noteWrite_core' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.noteWrite_core

/-- info: 'SvelteReactivity.Pkg07Reactivity09.noteWrite_rest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.noteWrite_rest

/-- info: 'SvelteReactivity.Pkg07Reactivity09.InvL.quietly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.InvL.quietly

/-- info: 'SvelteReactivity.Pkg07Reactivity09.fset_same_fields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.fset_same_fields

/-- info: 'SvelteReactivity.Pkg07Reactivity09.fset_dl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.fset_dl

/-- info: 'SvelteReactivity.Pkg07Reactivity09.mark_dl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.mark_dl

/-- info: 'SvelteReactivity.Pkg07Reactivity09.kill_dl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.kill_dl

/-- info: 'SvelteReactivity.Pkg07Reactivity09.drop_invL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.drop_invL

/-- info: 'SvelteReactivity.Pkg07Reactivity09.step_invL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.step_invL

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Steps.invL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Steps.invL

/-- info: 'SvelteReactivity.Pkg07Reactivity09.vcore_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.vcore_mem

/-- info: 'SvelteReactivity.Pkg07Reactivity09.running_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.running_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity09.vcore_running' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.vcore_running

/-- info: 'SvelteReactivity.Pkg07Reactivity09.RunOK.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.RunOK.of

/-- info: 'SvelteReactivity.Pkg07Reactivity09.InvV.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.InvV.keep

/-- info: 'SvelteReactivity.Pkg07Reactivity09.EffOK.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.EffOK.same

/-- info: 'SvelteReactivity.Pkg07Reactivity09.noteWrite_vcore' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.noteWrite_vcore

/-- info: 'SvelteReactivity.Pkg07Reactivity09.pass_vcore' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.pass_vcore

/-- info: 'SvelteReactivity.Pkg07Reactivity09.ownS_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.ownS_v

/-- info: 'SvelteReactivity.Pkg07Reactivity09.drop_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.drop_v

/-- info: 'SvelteReactivity.Pkg07Reactivity09.srcsCurrent_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.srcsCurrent_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity09.reach_direct' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.reach_direct

/-- info: 'SvelteReactivity.Pkg07Reactivity09.mark_effs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.mark_effs

/-- info: 'SvelteReactivity.Pkg07Reactivity09.marked_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.marked_ne

/-- info: 'SvelteReactivity.Pkg07Reactivity09.not_ownsRunning' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.not_ownsRunning

/-- info: 'SvelteReactivity.Pkg07Reactivity09.mark_sched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.mark_sched

/-- info: 'SvelteReactivity.Pkg07Reactivity09.wr_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.wr_v

/-- info: 'SvelteReactivity.Pkg07Reactivity09.endStatus_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.endStatus_stale

/-- info: 'SvelteReactivity.Pkg07Reactivity09.not_running_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.not_running_cons

/-- info: 'SvelteReactivity.Pkg07Reactivity09.step_invV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.step_invV

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Steps.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Steps.inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.go_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.go_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.emit_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.emit_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.abandon_effs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.abandon_effs

/-- info: 'SvelteReactivity.Pkg07Reactivity09.abandon_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.abandon_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.init_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.init_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.step_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.step_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.steps_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.steps_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.steps_idle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.steps_idle

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Arrives.exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Arrives.exec

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Arrives.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Arrives.steps

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Arrives.shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Arrives.shape

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Arrives.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Arrives.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity09.next_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.next_bind

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Arrives.bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Arrives.bind

/-- info: 'SvelteReactivity.Pkg07Reactivity09.conds_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.conds_next

/-- info: 'SvelteReactivity.Pkg07Reactivity09.conds_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.conds_head

/-- info: 'SvelteReactivity.Pkg07Reactivity09.step_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.step_kind

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Steps.kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Steps.kind

/-- info: 'SvelteReactivity.Pkg07Reactivity09.check_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.check_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity09.check_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.check_cases

/-- info: 'SvelteReactivity.Pkg07Reactivity09.next_unsafe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.next_unsafe

/-- info: 'SvelteReactivity.Pkg07Reactivity09.next_write' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.next_write

/-- info: 'SvelteReactivity.Pkg07Reactivity09.arrive_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.arrive_run

/-- info: 'SvelteReactivity.Pkg07Reactivity09.uncaught' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.uncaught

/-- info: 'SvelteReactivity.Pkg07Reactivity09.live_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.live_lt

/-- info: 'SvelteReactivity.Pkg07Reactivity09.beginE_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.beginE_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.arrive_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.arrive_kind

/-- info: 'SvelteReactivity.Pkg07Reactivity09.runE_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.runE_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity09.unsafe_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.unsafe_run

/-- info: 'SvelteReactivity.Pkg07Reactivity09.unsafe_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.unsafe_eval

/-- info: 'SvelteReactivity.Pkg07Reactivity09.effect_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.effect_passes

/-- info: 'SvelteReactivity.Pkg07Reactivity09.handler_passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.handler_passes

/-- info: 'SvelteReactivity.Pkg07Reactivity09.untracked_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.untracked_passes

/-- info: 'SvelteReactivity.Pkg07Reactivity09.untracked_block_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.untracked_block_passes

/-- info: 'SvelteReactivity.Pkg07Reactivity09.owned_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.owned_passes

/-- info: 'SvelteReactivity.Pkg07Reactivity09.EagersTo.eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.EagersTo.eq

/-- info: 'SvelteReactivity.Pkg07Reactivity09.eager_throws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.eager_throws

/-- info: 'SvelteReactivity.Pkg07Reactivity09.visit_dirty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.visit_dirty

/-- info: 'SvelteReactivity.Pkg07Reactivity09.visit_maybe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.visit_maybe

/-- info: 'SvelteReactivity.Pkg07Reactivity09.eager_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.eager_unsafe

/-- info: 'SvelteReactivity.Pkg07Reactivity09.newEff_new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.newEff_new

/-- info: 'SvelteReactivity.Pkg07Reactivity09.mkEff_throws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.mkEff_throws

/-- info: 'SvelteReactivity.Pkg07Reactivity09.exec_mkEff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.exec_mkEff

/-- info: 'SvelteReactivity.Pkg07Reactivity09.site_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.site_unsafe

/-- info: 'SvelteReactivity.Pkg07Reactivity09.ownS_fields' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.ownS_fields

/-- info: 'SvelteReactivity.Pkg07Reactivity09.shape_running' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.shape_running

/-- info: 'SvelteReactivity.Pkg07Reactivity09.memo_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.memo_unsafe

/-- info: 'SvelteReactivity.Pkg07Reactivity09.tag_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.tag_passes

/-- info: 'SvelteReactivity.Pkg07Reactivity09.trav_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.trav_throws

/-- info: 'SvelteReactivity.Pkg07Reactivity09.trav_goes_on' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.trav_goes_on

/-- info: 'SvelteReactivity.Pkg07Reactivity09.flush_throws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.flush_throws

/-- info: 'SvelteReactivity.Pkg07Reactivity09.run_deps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.run_deps

/-- info: 'SvelteReactivity.Pkg07Reactivity09.effect_deps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.effect_deps

/-- info: 'SvelteReactivity.Pkg07Reactivity09.derived_deps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.derived_deps

/-- info: 'SvelteReactivity.Pkg07Reactivity09.read_logged' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.read_logged

/-- info: 'SvelteReactivity.Pkg07Reactivity09.create_logged' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.create_logged

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Fr.running' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Fr.running

/-- info: 'SvelteReactivity.Pkg07Reactivity09.step_own_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.step_own_old

/-- info: 'SvelteReactivity.Pkg07Reactivity09.own_write_inert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.own_write_inert

/-- info: 'SvelteReactivity.Pkg07Reactivity09.foreign_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.foreign_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity09.endStatus_blame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.endStatus_blame

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Fr.head' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Fr.head

/-- info: 'SvelteReactivity.Pkg07Reactivity09.noteWrite_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.noteWrite_head

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Fr.popped' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Fr.popped

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Fr.end_' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Fr.end_

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Fr.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Fr.keep

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Fr.drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Fr.drop

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Fr.ownS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Fr.ownS

/-- info: 'SvelteReactivity.Pkg07Reactivity09.step_fr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.step_fr

/-- info: 'SvelteReactivity.Pkg07Reactivity09.step_gone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.step_gone

/-- info: 'SvelteReactivity.Pkg07Reactivity09.steps_fr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.steps_fr

/-- info: 'SvelteReactivity.Pkg07Reactivity09.foreign_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.foreign_false

/-- info: 'SvelteReactivity.Pkg07Reactivity09.owned_writes_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.owned_writes_quiet

/-- info: 'SvelteReactivity.Pkg07Reactivity09.flush_idle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.flush_idle

/-- info: 'SvelteReactivity.Pkg07Reactivity09.write_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.write_schedules

/-- info: 'SvelteReactivity.Pkg07Reactivity09.write_schedules_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.write_schedules_clean

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Later.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Later.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Steps.later' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Steps.later

/-- info: 'SvelteReactivity.Pkg07Reactivity09.step_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.step_later

/-- info: 'SvelteReactivity.Pkg07Reactivity09.steps_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.steps_later

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Later.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Later.inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.step_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.step_log

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Stale.keep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Stale.keep

/-- info: 'SvelteReactivity.Pkg07Reactivity09.running_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.running_tail

/-- info: 'SvelteReactivity.Pkg07Reactivity09.step_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.step_dead

/-- info: 'SvelteReactivity.Pkg07Reactivity09.step_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.step_stale

/-- info: 'SvelteReactivity.Pkg07Reactivity09.later_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.later_waits

/-- info: 'SvelteReactivity.Pkg07Reactivity09.flush_empty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.flush_empty

/-- info: 'SvelteReactivity.Pkg07Reactivity09.flushed_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.flushed_current

/-- info: 'SvelteReactivity.Pkg07Reactivity09.written_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.written_reruns

/-- info: 'SvelteReactivity.Pkg07Reactivity09.write_in_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.write_in_run

/-- info: 'SvelteReactivity.Pkg07Reactivity09.write_in_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.write_in_handler

/-- info: 'SvelteReactivity.Pkg07Reactivity09.reachable_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.reachable_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.owned_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.owned_derived

/-- info: 'SvelteReactivity.Pkg07Reactivity09.owned_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.owned_effect

/-- info: 'SvelteReactivity.Pkg07Reactivity09.child_depends' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.child_depends

/-- info: 'SvelteReactivity.Pkg07Reactivity09.child_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.child_reruns

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Cmd.runOps_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Cmd.runOps_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Examples.s0_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Examples.s0_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Examples.s1_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Examples.s1_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Examples.s2_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Examples.s2_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Examples.own2_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Examples.own2_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.Examples.s3_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.Examples.s3_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity09.body_steps.steps_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.body_steps.steps_has

/-- info: 'SvelteReactivity.Pkg07Reactivity09.owned_derived.later_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity09.owned_derived.later_log
