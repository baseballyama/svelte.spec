/-
  Annex D.1, package 05-derived-effects-07: the axioms of every theorem of the `Pkg05DerivedEffects07` modules. Only
  `propext`, `Classical.choice` and `Quot.sound` are allowed (formal/lean/README.md).
-/
import SvelteReactivity.Pkg05DerivedEffects07Go
import SvelteReactivity.Pkg05DerivedEffects07Fresh
import SvelteReactivity.Pkg05DerivedEffects07Live
import SvelteReactivity.Pkg05DerivedEffects07Log
import SvelteReactivity.Pkg05DerivedEffects07Inv
import SvelteReactivity.Pkg05DerivedEffects07View
import SvelteReactivity.Pkg05DerivedEffects07Machine
import SvelteReactivity.Pkg05DerivedEffects07Reqs
import SvelteReactivity.Pkg05DerivedEffects07Rerun
import SvelteReactivity.Pkg05DerivedEffects07Command
import SvelteReactivity.Pkg05DerivedEffects07Examples

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_enter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_enter

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.view_enter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.view_enter

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.rel_enter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.rel_enter

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.leave_stack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.leave_stack

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_leave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_leave

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_beginE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_beginE

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.dead_beginE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.dead_beginE

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.rel_beginE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.rel_beginE

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.endE_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.endE_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inFlush_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inFlush_q

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.andThen_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.andThen_q

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.seq_x' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.seq_x

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.seq_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.seq_q

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.exec_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.exec_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.get_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.get_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.evalD_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.evalD_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.update_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.update_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.check_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.check_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.runF_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.runF_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.runE_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.runE_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.mk_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.mk_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.destroy_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.destroy_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.destroyL_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.destroyL_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.tear_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.tear_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.visit_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.visit_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.loop_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.loop_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.flush_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.flush_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.body_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.body_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.go_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.go_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_init' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_init

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.hostCall_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.hostCall_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.step_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.step_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.steps_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.steps_snoc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Reach.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Reach.step

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.reach_ind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.reach_ind

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.reach_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.reach_inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.FreshN.succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.FreshN.succ

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.FreshN.le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.FreshN.le

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.fresh_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.fresh_all

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.fresh_ver' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.fresh_ver

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.fresh_der' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.fresh_der

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Fresh.ver' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Fresh.ver

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.freshN_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.freshN_mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.fresh_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.fresh_mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.freshN_push' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.freshN_push

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.fresh_push' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.fresh_push

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.fresh_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.fresh_deps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.EffOk.of_work' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.EffOk.of_work

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.not_bad' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.not_bad

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.L.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.L.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.L.ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.L.ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.L.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.L.same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.L.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.L.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.L.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.L.change

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_setE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_setE

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_emit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_emit

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_bad' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_bad

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_note' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_note

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_setSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_setSrc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_newSrc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_newSrc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_newDer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_newDer

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.addKid_work' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.addKid_work

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_newEff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_newEff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_startWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_startWork

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_endWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_endWork

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_job' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_job

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_on' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_on

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_beginT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_beginT

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_kill' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_kill

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_clearKids' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_clearKids

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Calm.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Calm.split

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.AccOk.step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.AccOk.step

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.L.close' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.L.close

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.l_beginD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.l_beginD

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.note_acc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.note_acc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.exec_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.exec_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.get_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.get_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.update_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.update_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.check_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.check_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.runF_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.runF_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.andThen_l' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.andThen_l

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.andThen_okv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.andThen_okv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.runE_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.runE_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.mk_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.mk_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.destroy_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.destroy_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.destroyL_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.destroyL_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.visit_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.visit_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.loop_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.loop_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.flush_live' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.flush_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.tear_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.tear_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.body_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.body_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.go_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.go_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Live.step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Live.step

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.hostCall_l' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.hostCall_l

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.live_init' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.live_init

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.after_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.after_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.after_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.after_one

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.view_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.view_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.vstep_enter_stack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.vstep_enter_stack

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.frame_fr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.frame_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.vstep_leave_stack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.vstep_leave_stack

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.vstep_flat_stack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.vstep_flat_stack

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.closed_prefix_ev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.closed_prefix_ev

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.depth_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.depth_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.depth_flat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.depth_flat

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.closed_depth' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.closed_depth

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.no_direct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.no_direct

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.depth_shift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.depth_shift

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.closed_prefix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.closed_prefix

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.closed_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.closed_after

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.open_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.open_view

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.open_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.open_top

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.NoEnd.snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.NoEnd.snoc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.vstep_last_flat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.vstep_last_flat

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.last_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.last_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.closed_cur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.closed_cur

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.upd_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.upd_same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.upd_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.upd_ne

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.view_emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.view_emit

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.DeadLe.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.DeadLe.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.DeadLe.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.DeadLe.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Q.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Q.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Q.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Q.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.isDead_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.isDead_mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Rel.q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Rel.q

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.addR_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.addR_nil

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.addR_addR' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.addR_addR

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Q.x' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Q.x

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.X.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.X.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Inv.core' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Inv.core

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Q.core' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Q.core

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Inv.emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Inv.emit

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Q.emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Q.emit

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.bump_core' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.bump_core

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.bump_log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.bump_log

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Inv.bump' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Inv.bump

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Q.bump' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Q.bump

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.cur_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.cur_cons

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Rel.tracking' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Rel.tracking

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_note' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_note

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.x_note' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.x_note

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.rd_wrote' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.rd_wrote

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_wrote' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_wrote

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.q_wrote' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.q_wrote

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_setSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_setSrc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.q_setSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.q_setSrc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_newSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_newSrc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.q_newSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.q_newSrc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_newDer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_newDer

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.q_newDer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.q_newDer

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_setE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_setE

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.q_setE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.q_setE

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_clearKids' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_clearKids

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.q_clearKids' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.q_clearKids

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_kill' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_kill

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.q_kill' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.q_kill

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_addEff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_addEff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.q_addEff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.q_addEff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_addKid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_addKid

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.q_addKid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.q_addKid

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_newEff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_newEff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.q_newEff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.q_newEff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.newEff_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.newEff_new

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_startWork' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_startWork

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.q_startWork' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.q_startWork

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.countP_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.countP_erase

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inv_endWork' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inv_endWork

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.q_endWork' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.q_endWork

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.view_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.view_snoc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.logGood_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.logGood_nil

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.LogGood.snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.LogGood.snoc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.mem_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.mem_order

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.good_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.good_at

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.frame_tracking' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.frame_tracking

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.tracking_position' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.tracking_position

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.tracking_somewhere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.tracking_somewhere

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.await_later' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.await_later

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.later_callback' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.later_callback

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.direct_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.direct_iff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.deps_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.deps_sync

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.inner_not_read' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.inner_not_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.teardown_this' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.teardown_this

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.teardown_receives' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.teardown_receives

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.teardown_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.teardown_returned

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.non_function_ignored' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.non_function_ignored

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.create_any' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.create_any

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.run_throws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.run_throws

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.not_callable_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.not_callable_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.visit_throws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.visit_throws

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.loop_throws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.loop_throws

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.flushSync_throws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.flushSync_throws

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.run_in_flush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.run_in_flush

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.ran_of_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.ran_of_call

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.write_runs_nothing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.write_runs_nothing

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.settled_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.settled_same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.reach_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.reach_live

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.change_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.change_schedules

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.write_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.write_schedules

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.drained_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.drained_settled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.job_settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.job_settles

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.flushSync_settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.flushSync_settles

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.frame_ae' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.frame_ae

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.pending_position' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.pending_position

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.pending_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.pending_zero

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.pending_throws_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.pending_throws_iff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.pending_result' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.pending_result

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Cmd.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Cmd.one

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Cmd.drain_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Cmd.drain_steps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Cmd.perform_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Cmd.perform_steps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Cmd.runOps_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Cmd.runOps_steps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Examples.reachW' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Examples.reachW

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Examples.reachA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Examples.reachA

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Examples.logA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Examples.logA

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Examples.logT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Examples.logT

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.sub_sb' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.sub_sb

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.order_sb' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.order_sb

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.same_then' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.same_then

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.exec_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.exec_same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.newEff_sb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.newEff_sb

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.body_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.body_same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.go_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.go_same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.N.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.N.same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.N.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.N.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.N.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.N.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.N.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.N.one

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.N.snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.N.snoc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.n_newEff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.n_newEff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.n_startWork' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.n_startWork

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.n_endWork' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.n_endWork

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.n_then' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.n_then

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.body_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.body_n

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.go_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.go_n

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.frame_reads' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.frame_reads

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.vstep_writes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.vstep_writes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.after_writes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.after_writes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.Past.step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.Past.step

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.past_view' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.past_view

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.no_run_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.no_run_last

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.write_queues' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.write_queues

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.armed_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.armed_kept

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.reruns

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.fresh_setSrc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.fresh_setSrc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.fresh_not_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.fresh_not_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.not_dependency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.not_dependency

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.create_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.create_same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.create_waits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.create_waits

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.not_callable_visit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.not_callable_visit

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.frame_ar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.frame_ar

/-- info: 'SvelteReactivity.Pkg05DerivedEffects07.pending_unowned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects07.pending_unowned
