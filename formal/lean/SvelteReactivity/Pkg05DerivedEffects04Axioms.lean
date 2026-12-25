/-
  Annex D.1, package 05-derived-effects-04: the axioms of every theorem of the `Pkg05DerivedEffects04` modules. Only
  `propext`, `Classical.choice` and `Quot.sound` are allowed (formal/lean/README.md).
-/
import SvelteReactivity.Pkg05DerivedEffects04Micro
import SvelteReactivity.Pkg05DerivedEffects04Inv
import SvelteReactivity.Pkg05DerivedEffects04Go
import SvelteReactivity.Pkg05DerivedEffects04Frames
import SvelteReactivity.Pkg05DerivedEffects04History
import SvelteReactivity.Pkg05DerivedEffects04Reqs
import SvelteReactivity.Pkg05DerivedEffects04Owned
import SvelteReactivity.Pkg05DerivedEffects04Flush
import SvelteReactivity.Pkg05DerivedEffects04Why
import SvelteReactivity.Pkg05DerivedEffects04Command
import SvelteReactivity.Pkg05DerivedEffects04Examples

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Mic.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Mic.one

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Steps.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Steps.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Mic.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Mic.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Steps.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Steps.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Steps.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Steps.keep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.owes_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.owes_snoc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.snoc_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.snoc_split

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.OwnedGone.snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.OwnedGone.snoc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.plain_owes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.plain_owes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.InvE.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.InvE.of

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.running_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.running_cons

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.onTop_running' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.onTop_running

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.invE_ownS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.invE_ownS

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.InvE.setE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.InvE.setE

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.InvE.setD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.InvE.setD

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_invE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_invE

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Shape.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Shape.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Shape.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Shape.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Shape.of_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Shape.of_eq

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Shape.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Shape.nil

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.running_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.running_map

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Shape.running' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Shape.running

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Ok.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Ok.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Ok.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Ok.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Ok.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Ok.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Steps.inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Steps.inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Ok.inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Ok.inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Mic.ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Mic.ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.fset_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.fset_get

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Mono.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Mono.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Mono.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Mono.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Mono.setE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Mono.setE

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Mono.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Mono.of

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.ownS_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.ownS_mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_monoS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_monoS

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Steps.monoS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Steps.monoS

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.quiet_set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.quiet_set

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.quiet_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.quiet_same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.ownS_running' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.ownS_running

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.ownS_effs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.ownS_effs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.track_running' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.track_running

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.stampS_running' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.stampS_running

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.popRun_running' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.popRun_running

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_quiet

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Steps.quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Steps.quiet

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.New.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.New.left

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.New.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.New.right

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.New.last' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.New.last

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.New.mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.New.mem

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Mono.mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Mono.mem

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.andThen_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.andThen_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.andThen_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.andThen_eq

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.noteOk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.noteOk

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.ownS_shape' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.ownS_shape

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.track_shape' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.track_shape

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.stamp_shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.stamp_shape

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.setVal_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.setVal_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.addReact_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.addReact_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.addReacts_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.addReacts_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.attach_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.attach_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.commitE_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.commitE_runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.markDead_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.markDead_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.shape_top' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.shape_top

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.shape_pop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.shape_pop

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Pre.of_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Pre.of_mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.good_tear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.good_tear

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.good_runE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.good_runE

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.good_evalD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.good_evalD

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.good_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.good_body

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.go_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.go_good

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mem_note' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mem_note

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.stamp_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.stamp_fst

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.InvF.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.InvF.of

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.InvF.ownS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.InvF.ownS

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.InvF.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.InvF.push

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.InvF.popRun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.InvF.popRun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_invF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_invF

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.InvV.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.InvV.of

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.InvV.curVer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.InvV.curVer

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.setE_deps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.setE_deps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.InvV.setE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.InvV.setE

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.InvV.setD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.InvV.setD

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.InvV.ownS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.InvV.ownS

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_invV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_invV

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Steps.invAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Steps.invAll

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.init_rest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.init_rest

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Op.pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Op.pre

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.step_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.step_steps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.step_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.step_rest

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.steps_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.steps_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.SameE.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.SameE.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.same_set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.same_set

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_eff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_eff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_running' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_running

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_recs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_recs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.steps_recs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.steps_recs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_conn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_conn

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.steps_conn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.steps_conn

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.kept

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_cause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_cause

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.New.split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.New.split

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.New.irrefl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.New.irrefl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.suspended_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.suspended_steps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.on_or_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.on_or_off

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Off.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Off.steps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.susp_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.susp_left

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Always.snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Always.snoc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_alternate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_alternate

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Steps.alternate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Steps.alternate

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.go_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.go_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.go_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.go_post

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.validate_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.validate_eq

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.creation_throws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.creation_throws

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.orphan_throws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.orphan_throws

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.handler_orphan' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.handler_orphan

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.unowned_throws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.unowned_throws

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.unowned_read_throws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.unowned_read_throws

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.in_teardown_throws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.in_teardown_throws

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.teardown_creates_nothing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.teardown_creates_nothing

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.teardown_context' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.teardown_context

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.effect_has_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.effect_has_parent

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.write_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.write_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.assign_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.assign_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.assign_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.assign_value

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.untracked_write' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.untracked_write

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.effect_write' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.effect_write

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.owned_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.owned_write

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.created_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.created_write

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.created_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.created_assign

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.other_write' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.other_write

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.root_not_validated' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.root_not_validated

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.root_function_creates' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.root_function_creates

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.root_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.root_independent

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.owned_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.owned_created

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.owned_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.owned_gone

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.stays_owned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.stays_owned

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_kids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_kids

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.destroyL_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.destroyL_dead

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.suspend_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.suspend_cons

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.suspend_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.suspend_off

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.suspend_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.suspend_turn

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.disconnect_suspends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.disconnect_suspends

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.suspended_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.suspended_ops

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.code_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.code_keeps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.disconnect_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.disconnect_keeps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.resume_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.resume_runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.reconn_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.reconn_runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.read_reconnects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.read_reconnects

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Fresh.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Fresh.of

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.update_fresh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.update_fresh

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.read_reconnects_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.read_reconnects_fresh

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_stored

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.steps_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.steps_stored

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.run_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.run_tracks

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Still.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Still.split

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Keep.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Keep.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Keep.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Keep.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_keep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.steps_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.steps_keep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.start_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.start_counts

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.evalD_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.evalD_counts

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Fresh.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Fresh.keep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Fresh.ver' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Fresh.ver

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.check_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.check_still

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Settled.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Settled.keep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.visit_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.visit_settled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.users_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.users_still

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_coll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_coll

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.steps_coll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.steps_coll

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Reached.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Reached.keep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.trav_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.trav_still

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.round_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.round_still

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.flush_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.flush_settled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_sver' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_sver

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.steps_sver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.steps_sver

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.write_newer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.write_newer

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.settled_or_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.settled_or_runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.change_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.change_runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.no_teardown_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.no_teardown_runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.tracked_change_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.tracked_change_runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.steps_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.steps_kids

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Blame.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Blame.left

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Blame.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Blame.right

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.lasts_tg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.lasts_tg

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_owner

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.steps_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.steps_owner

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.CtxOk.steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.CtxOk.steps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.join

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.lasts_no' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.lasts_no

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.weak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.weak

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.inTd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.inTd

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.andThen_Y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.andThen_Y

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.andThen_acc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.andThen_acc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.madeLog_mic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.madeLog_mic

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.prim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.prim

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.log_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.log_same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.log_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.log_one

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.kids_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.kids_same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.kids_set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.kids_set

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.calm_ownS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.calm_ownS

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_calm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_calm

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.destroying' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.destroying

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.create

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.attach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.attach

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.calm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.calm

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.note' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.note

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.addReacts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.addReacts

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.setVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.setVal

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.popRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.popRun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Y.markDead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Y.markDead

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.lvl_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.lvl_le

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.kid_blame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.kid_blame

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.fine_runE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.fine_runE

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.fine_evalD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.fine_evalD

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.fine_body' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.fine_body

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.go_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.go_fine

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.init_known' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.init_known

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.step_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.step_fine

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.steps_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.steps_fine

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.steps_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.steps_known

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.teardown_call_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.teardown_call_creates

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.run_teardown_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.run_teardown_creates

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.made_by_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.made_by_owner

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.unowned_creates_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.unowned_creates_none

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.destroyed_why' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.destroyed_why

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.mic_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.mic_dead

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.steps_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.steps_dead

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.New.of_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.New.of_mem

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.reconnect_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.reconnect_runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.change_runs_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.change_runs_ops

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.no_teardown_runs_why' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.no_teardown_runs_why

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Cmd.runOps_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Cmd.runOps_steps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Ex.connected_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Ex.connected_rest

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Ex.disconnected_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Ex.disconnected_rest

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Ex.fresh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Ex.fresh

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Ex.resuming_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Ex.resuming_inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects04.Ex.running0_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects04.Ex.running0_inv
