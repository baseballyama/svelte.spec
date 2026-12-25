/-
  Annex D.1, package 07-reactivity-03 (sec-destroyeffect, sec-pauseeffect): axiom audit of the theorems of
  `Pkg07Reactivity03*.lean`. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The
  checks of `Pkg07Reactivity03Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg07Reactivity03Examples

/-- info: 'SvelteReactivity.Pkg07Reactivity03.createP_top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.createP_top

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Q.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Q.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Q.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Q.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Mono.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Mono.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Mono.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Mono.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity03.WF.lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.WF.lt

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Kd.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Kd.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Kd.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Kd.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity03.E1.kd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.E1.kd

/-- info: 'SvelteReactivity.Pkg07Reactivity03.E1.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.E1.mono

/-- info: 'SvelteReactivity.Pkg07Reactivity03.E1.wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.E1.wf

/-- info: 'SvelteReactivity.Pkg07Reactivity03.E1.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.E1.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Q.e1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Q.e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.E1.q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.E1.q

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Q.aft' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Q.aft

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Q.qaft' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Q.qaft

/-- info: 'SvelteReactivity.Pkg07Reactivity03.E1.oset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.E1.oset

/-- info: 'SvelteReactivity.Pkg07Reactivity03.E1.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.E1.same

/-- info: 'SvelteReactivity.Pkg07Reactivity03.E1At.e1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.E1At.e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.E1At.set' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.E1At.set

/-- info: 'SvelteReactivity.Pkg07Reactivity03.E1At.q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.E1At.q

/-- info: 'SvelteReactivity.Pkg07Reactivity03.setReq_form' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.setReq_form

/-- info: 'SvelteReactivity.Pkg07Reactivity03.setReq_e1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.setReq_e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.E1At.setReq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.E1At.setReq

/-- info: 'SvelteReactivity.Pkg07Reactivity03.raise_e1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.raise_e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.clearKids_e1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.clearKids_e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.detach_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.detach_wf

/-- info: 'SvelteReactivity.Pkg07Reactivity03.unlink_e1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.unlink_e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abruptR_e1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abruptR_e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.attach_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.attach_wf

/-- info: 'SvelteReactivity.Pkg07Reactivity03.kill_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.kill_wf

/-- info: 'SvelteReactivity.Pkg07Reactivity03.createP_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.createP_mono

/-- info: 'SvelteReactivity.Pkg07Reactivity03.schedule_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.schedule_q

/-- info: 'SvelteReactivity.Pkg07Reactivity03.ensureBatch_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.ensureBatch_q

/-- info: 'SvelteReactivity.Pkg07Reactivity03.markRun_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.markRun_q

/-- info: 'SvelteReactivity.Pkg07Reactivity03.wr_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.wr_q

/-- info: 'SvelteReactivity.Pkg07Reactivity03.wrList_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.wrList_q

/-- info: 'SvelteReactivity.Pkg07Reactivity03.drainD_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.drainD_q

/-- info: 'SvelteReactivity.Pkg07Reactivity03.readE_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.readE_q

/-- info: 'SvelteReactivity.Pkg07Reactivity03.asgE_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.asgE_q

/-- info: 'SvelteReactivity.Pkg07Reactivity03.markReq_e1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.markReq_e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.setRq_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.setRq_q

/-- info: 'SvelteReactivity.Pkg07Reactivity03.isDirtyE_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.isDirtyE_q

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abortE_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abortE_form

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abortE_e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abortE_e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.teardownE_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.teardownE_form

/-- info: 'SvelteReactivity.Pkg07Reactivity03.teardownE_e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.teardownE_e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.passW_e' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.passW_e

/-- info: 'SvelteReactivity.Pkg07Reactivity03.commitR_e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.commitR_e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.startRun_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.startRun_mono

/-- info: 'SvelteReactivity.Pkg07Reactivity03.tearO_e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.tearO_e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.commitO_e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.commitO_e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.commitO_owned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.commitO_owned

/-- info: 'SvelteReactivity.Pkg07Reactivity03.tearO_owned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.tearO_owned

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Res.tr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Res.tr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Res.e1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Res.e1

/-- info: 'SvelteReactivity.Pkg07Reactivity03.topEff_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.topEff_lt

/-- info: 'SvelteReactivity.Pkg07Reactivity03.goO_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.goO_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity03.goO_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.goO_mono

/-- info: 'SvelteReactivity.Pkg07Reactivity03.runOp_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.runOp_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity03.oreach_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.oreach_wf

/-- info: 'SvelteReactivity.Pkg07Reactivity03.oreach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.oreach_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Ph.go_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Ph.go_append

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Shows.congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Shows.congr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.oset_rec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.oset_rec

/-- info: 'SvelteReactivity.Pkg07Reactivity03.oset_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.oset_same

/-- info: 'SvelteReactivity.Pkg07Reactivity03.oset_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.oset_none

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Q.li' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Q.li

/-- info: 'SvelteReactivity.Pkg07Reactivity03.LI.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.LI.same

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Shows.other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Shows.other

/-- info: 'SvelteReactivity.Pkg07Reactivity03.LI.abortE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.LI.abortE

/-- info: 'SvelteReactivity.Pkg07Reactivity03.LI.teardownE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.LI.teardownE

/-- info: 'SvelteReactivity.Pkg07Reactivity03.runsOf_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.runsOf_cons

/-- info: 'SvelteReactivity.Pkg07Reactivity03.LI.startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.LI.startRun

/-- info: 'SvelteReactivity.Pkg07Reactivity03.LI.markDead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.LI.markDead

/-- info: 'SvelteReactivity.Pkg07Reactivity03.LI.commitRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.LI.commitRun

/-- info: 'SvelteReactivity.Pkg07Reactivity03.LI.abruptRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.LI.abruptRun

/-- info: 'SvelteReactivity.Pkg07Reactivity03.LI.createP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.LI.createP

/-- info: 'SvelteReactivity.Pkg07Reactivity03.tearO_nb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.tearO_nb

/-- info: 'SvelteReactivity.Pkg07Reactivity03.commitO_nb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.commitO_nb

/-- info: 'SvelteReactivity.Pkg07Reactivity03.LI.setReq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.LI.setReq

/-- info: 'SvelteReactivity.Pkg07Reactivity03.life_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.life_stable

/-- info: 'SvelteReactivity.Pkg07Reactivity03.settle_ev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.settle_ev

/-- info: 'SvelteReactivity.Pkg07Reactivity03.LI.settle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.LI.settle

/-- info: 'SvelteReactivity.Pkg07Reactivity03.life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.life

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Gr.un' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Gr.un

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Rs.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Rs.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Rs.tr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Rs.tr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Rs.drop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Rs.drop

/-- info: 'SvelteReactivity.Pkg07Reactivity03.E1.rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.E1.rs

/-- info: 'SvelteReactivity.Pkg07Reactivity03.detach_rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.detach_rs

/-- info: 'SvelteReactivity.Pkg07Reactivity03.kill_rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.kill_rs

/-- info: 'SvelteReactivity.Pkg07Reactivity03.createP_rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.createP_rs

/-- info: 'SvelteReactivity.Pkg07Reactivity03.attach_rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.attach_rs

/-- info: 'SvelteReactivity.Pkg07Reactivity03.startRun_rs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.startRun_rs

/-- info: 'SvelteReactivity.Pkg07Reactivity03.clearKids_un' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.clearKids_un

/-- info: 'SvelteReactivity.Pkg07Reactivity03.goO_ti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.goO_ti

/-- info: 'SvelteReactivity.Pkg07Reactivity03.oreach_ti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.oreach_ti

/-- info: 'SvelteReactivity.Pkg07Reactivity03.oreach_exc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.oreach_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity03.TI.lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.TI.lt

/-- info: 'SvelteReactivity.Pkg07Reactivity03.flatMap_congr'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.flatMap_congr'

/-- info: 'SvelteReactivity.Pkg07Reactivity03.destroyEv_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.destroyEv_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity03.destroyEv_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.destroyEv_dead

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Z.le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Z.le

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Under.z' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Under.z

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Z.up' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Z.up

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Z.disj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Z.disj

/-- info: 'SvelteReactivity.Pkg07Reactivity03.isRootB_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.isRootB_congr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.destroyEv_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.destroyEv_congr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.ZK.z' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.ZK.z

/-- info: 'SvelteReactivity.Pkg07Reactivity03.kidsEv_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.kidsEv_congr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.nb_stable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.nb_stable

/-- info: 'SvelteReactivity.Pkg07Reactivity03.goO_nb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.goO_nb

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abortE_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abortE_kids

/-- info: 'SvelteReactivity.Pkg07Reactivity03.destroy_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.destroy_exact

/-- info: 'SvelteReactivity.Pkg07Reactivity03.destroy_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.destroy_halts

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Before.infix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Before.infix

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Before.of_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Before.of_mem

/-- info: 'SvelteReactivity.Pkg07Reactivity03.mem_tds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.mem_tds

/-- info: 'SvelteReactivity.Pkg07Reactivity03.tds_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.tds_append

/-- info: 'SvelteReactivity.Pkg07Reactivity03.OReach.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.OReach.ok

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Ok.go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Ok.go

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Ok.clear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Ok.clear

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abortEv_tds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abortEv_tds

/-- info: 'SvelteReactivity.Pkg07Reactivity03.destroyEv_infix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.destroyEv_infix

/-- info: 'SvelteReactivity.Pkg07Reactivity03.mem_destroyEv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.mem_destroyEv

/-- info: 'SvelteReactivity.Pkg07Reactivity03.mem_destroy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.mem_destroy

/-- info: 'SvelteReactivity.Pkg07Reactivity03.mem_kidsEv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.mem_kidsEv

/-- info: 'SvelteReactivity.Pkg07Reactivity03.destroyEv_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.destroyEv_nodup

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Desc.trans'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Desc.trans'

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Desc.up' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Desc.up

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Z.up'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Z.up'

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Under.nonroot' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Under.nonroot

/-- info: 'SvelteReactivity.Pkg07Reactivity03.root_apart' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.root_apart

/-- info: 'SvelteReactivity.Pkg07Reactivity03.destroy_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.destroy_events

/-- info: 'SvelteReactivity.Pkg07Reactivity03.teardown_on_destroy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.teardown_on_destroy

/-- info: 'SvelteReactivity.Pkg07Reactivity03.teardown_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.teardown_order

/-- info: 'SvelteReactivity.Pkg07Reactivity03.setReq_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.setReq_same

/-- info: 'SvelteReactivity.Pkg07Reactivity03.commitR_ev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.commitR_ev

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abruptR_ev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abruptR_ev

/-- info: 'SvelteReactivity.Pkg07Reactivity03.goO_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.goO_ev

/-- info: 'SvelteReactivity.Pkg07Reactivity03.rerun_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.rerun_order

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abort_before_teardowns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abort_before_teardowns

/-- info: 'SvelteReactivity.Pkg07Reactivity03.rec_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.rec_mono

/-- info: 'SvelteReactivity.Pkg07Reactivity03.rec_kd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.rec_kd

/-- info: 'SvelteReactivity.Pkg07Reactivity03.startRun_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.startRun_mk

/-- info: 'SvelteReactivity.Pkg07Reactivity03.attach_mk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.attach_mk

/-- info: 'SvelteReactivity.Pkg07Reactivity03.detach_mk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.detach_mk

/-- info: 'SvelteReactivity.Pkg07Reactivity03.kill_mk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.kill_mk

/-- info: 'SvelteReactivity.Pkg07Reactivity03.createP_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.createP_mk

/-- info: 'SvelteReactivity.Pkg07Reactivity03.root_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.root_stable

/-- info: 'SvelteReactivity.Pkg07Reactivity03.ownOk_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.ownOk_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity03.root_not_destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.root_not_destroyed

/-- info: 'SvelteReactivity.Pkg07Reactivity03.root_subtree_untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.root_subtree_untouched

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Silent.not_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Silent.not_mem

/-- info: 'SvelteReactivity.Pkg07Reactivity03.step_silent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.step_silent

/-- info: 'SvelteReactivity.Pkg07Reactivity03.go_silent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.go_silent

/-- info: 'SvelteReactivity.Pkg07Reactivity03.split_first' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.split_first

/-- info: 'SvelteReactivity.Pkg07Reactivity03.snoc_ind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.snoc_ind

/-- info: 'SvelteReactivity.Pkg07Reactivity03.go_snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.go_snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity03.go_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.go_re

/-- info: 'SvelteReactivity.Pkg07Reactivity03.go_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.go_some

/-- info: 'SvelteReactivity.Pkg07Reactivity03.go_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.go_cons

/-- info: 'SvelteReactivity.Pkg07Reactivity03.go_re_stays' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.go_re_stays

/-- info: 'SvelteReactivity.Pkg07Reactivity03.not_reentered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.not_reentered

/-- info: 'SvelteReactivity.Pkg07Reactivity03.teardown_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.teardown_once

/-- info: 'SvelteReactivity.Pkg07Reactivity03.teardown_has_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.teardown_has_run

/-- info: 'SvelteReactivity.Pkg07Reactivity03.destroyed_never_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.destroyed_never_starts

/-- info: 'SvelteReactivity.Pkg07Reactivity03.setReq_rec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.setReq_rec

/-- info: 'SvelteReactivity.Pkg07Reactivity03.non_function_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.non_function_return

/-- info: 'SvelteReactivity.Pkg07Reactivity03.non_function_no_teardown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.non_function_no_teardown

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Ke.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Ke.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Ke.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Ke.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Q.ke' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Q.ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Ke.rec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Ke.rec

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abortE_ke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abortE_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.teardownE_ke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.teardownE_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.startRun_ke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.startRun_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.unlink_ke' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.unlink_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.kill_ke' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.kill_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.commitRun_ke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.commitRun_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abruptRun_ke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abruptRun_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.createP_ke' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.createP_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.attach_ke' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.attach_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.detach_ke' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.detach_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.clearKids_ke' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.clearKids_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.setReq_ke' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.setReq_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.markReq_ke' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.markReq_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.commitR_ke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.commitR_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abruptR_ke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abruptR_ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Quiet.ke' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Quiet.ke

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Quiet.kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Quiet.kill

/-- info: 'SvelteReactivity.Pkg07Reactivity03.quiet_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.quiet_stable

/-- info: 'SvelteReactivity.Pkg07Reactivity03.quiet_init' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.quiet_init

/-- info: 'SvelteReactivity.Pkg07Reactivity03.no_dependencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.no_dependencies

/-- info: 'SvelteReactivity.Pkg07Reactivity03.no_dependencies_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.no_dependencies_task

/-- info: 'SvelteReactivity.Pkg07Reactivity03.NoDeps.setReq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.NoDeps.setReq

/-- info: 'SvelteReactivity.Pkg07Reactivity03.reads_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.reads_nothing

/-- info: 'SvelteReactivity.Pkg07Reactivity03.goO_exc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.goO_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity03.spawn_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.spawn_last

/-- info: 'SvelteReactivity.Pkg07Reactivity03.write_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.write_schedules

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Kr.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Kr.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Kr.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Kr.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Q.kr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Q.kr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Kr.rec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Kr.rec

/-- info: 'SvelteReactivity.Pkg07Reactivity03.teardownE_kr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.teardownE_kr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.setReq_kr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.setReq_kr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.commitRun_kr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.commitRun_kr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abruptRun_kr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abruptRun_kr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.markDead_kr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.markDead_kr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.restore_kr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.restore_kr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Kept.kr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Kept.kr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Kept.abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Kept.abort

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Kept.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Kept.start

/-- info: 'SvelteReactivity.Pkg07Reactivity03.kept_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.kept_stable

/-- info: 'SvelteReactivity.Pkg07Reactivity03.signal_requested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.signal_requested

/-- info: 'SvelteReactivity.Pkg07Reactivity03.signal_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.signal_kept

/-- info: 'SvelteReactivity.Pkg07Reactivity03.signal_kept_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.signal_kept_ops

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Se.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Se.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Se.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Se.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Se.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Se.same

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Se.life' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Se.life

/-- info: 'SvelteReactivity.Pkg07Reactivity03.OffSt.se' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.OffSt.se

/-- info: 'SvelteReactivity.Pkg07Reactivity03.NewSt.gr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.NewSt.gr

/-- info: 'SvelteReactivity.Pkg07Reactivity03.IN.se' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.IN.se

/-- info: 'SvelteReactivity.Pkg07Reactivity03.runTd_se' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.runTd_se

/-- info: 'SvelteReactivity.Pkg07Reactivity03.runTeardown_se' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.runTeardown_se

/-- info: 'SvelteReactivity.Pkg07Reactivity03.destroyTail_se' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.destroyTail_se

/-- info: 'SvelteReactivity.Pkg07Reactivity03.destroy_se' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.destroy_se

/-- info: 'SvelteReactivity.Pkg07Reactivity03.destroyKids_se' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.destroyKids_se

/-- info: 'SvelteReactivity.Pkg07Reactivity03.boundaryUp_se' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.boundaryUp_se

/-- info: 'SvelteReactivity.Pkg07Reactivity03.invokeBoundary_se' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.invokeBoundary_se

/-- info: 'SvelteReactivity.Pkg07Reactivity03.handleError_se' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.handleError_se

/-- info: 'SvelteReactivity.Pkg07Reactivity03.runBody_se' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.runBody_se

/-- info: 'SvelteReactivity.Pkg07Reactivity03.fresh_se' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.fresh_se

/-- info: 'SvelteReactivity.Pkg07Reactivity03.runEffect_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.runEffect_new

/-- info: 'SvelteReactivity.Pkg07Reactivity03.fresh_new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.fresh_new

/-- info: 'SvelteReactivity.Pkg07Reactivity03.runEffect_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.runEffect_in

/-- info: 'SvelteReactivity.Pkg07Reactivity03.visit_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.visit_in

/-- info: 'SvelteReactivity.Pkg07Reactivity03.pass_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.pass_in

/-- info: 'SvelteReactivity.Pkg07Reactivity03.commit_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.commit_in

/-- info: 'SvelteReactivity.Pkg07Reactivity03.step_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.step_in

/-- info: 'SvelteReactivity.Pkg07Reactivity03.raise_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.raise_in

/-- info: 'SvelteReactivity.Pkg07Reactivity03.flush_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.flush_in

/-- info: 'SvelteReactivity.Pkg07Reactivity03.RS.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.RS.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity03.RS.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.RS.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity03.resumeOne_rs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.resumeOne_rs

/-- info: 'SvelteReactivity.Pkg07Reactivity03.resumeRec_rs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.resumeRec_rs

/-- info: 'SvelteReactivity.Pkg07Reactivity03.resume_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.resume_covers

/-- info: 'SvelteReactivity.Pkg07Reactivity03.pause_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.pause_covers

/-- info: 'SvelteReactivity.Pkg07Reactivity03.inert_not_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.inert_not_run

/-- info: 'SvelteReactivity.Pkg07Reactivity03.resume_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.resume_schedules

/-- info: 'SvelteReactivity.Pkg07Reactivity03.resume_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.resume_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Cmd.treeGraph_std' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Cmd.treeGraph_std

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Examples.g_std' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Examples.g_std

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Examples.st_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Examples.st_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Examples.st_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Examples.st_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Examples.desc_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Examples.desc_le

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Examples.tree_acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Examples.tree_acyclic

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Examples.tree_std' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Examples.tree_std

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Examples.written_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Examples.written_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Examples.written_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Examples.written_later

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Examples.two_resumed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Examples.two_resumed

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Fo.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Fo.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Fo.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Fo.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Fo.eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Fo.eq

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Fo.oset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Fo.oset

/-- info: 'SvelteReactivity.Pkg07Reactivity03.RV.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.RV.step

/-- info: 'SvelteReactivity.Pkg07Reactivity03.RV.q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.RV.q

/-- info: 'SvelteReactivity.Pkg07Reactivity03.RV.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.RV.same

/-- info: 'SvelteReactivity.Pkg07Reactivity03.El.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.El.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity03.clearKids_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.clearKids_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.detach_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.detach_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.attach_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.attach_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abortE_fo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abortE_fo

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abortE_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abortE_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.teardownE_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.teardownE_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.markDead_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.markDead_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.setReq_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.setReq_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.markReq_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.markReq_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.setRq_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.setRq_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.wr_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.wr_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.ensureBatch_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.ensureBatch_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.schedule_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.schedule_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.asgE_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.asgE_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.readE_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.readE_ver

/-- info: 'SvelteReactivity.Pkg07Reactivity03.readT_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.readT_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.readU_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.readU_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.isDirtyE_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.isDirtyE_el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Done.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Done.same

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Done.el' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Done.el

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Done.exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Done.exc

/-- info: 'SvelteReactivity.Pkg07Reactivity03.raise_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.raise_done

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Done.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Done.seq

/-- info: 'SvelteReactivity.Pkg07Reactivity03.createP_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.createP_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity03.startRun_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.startRun_done

/-- info: 'SvelteReactivity.Pkg07Reactivity03.commitRun_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.commitRun_ver

/-- info: 'SvelteReactivity.Pkg07Reactivity03.commitR_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.commitR_done

/-- info: 'SvelteReactivity.Pkg07Reactivity03.abruptR_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.abruptR_done

/-- info: 'SvelteReactivity.Pkg07Reactivity03.tearO_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.tearO_done

/-- info: 'SvelteReactivity.Pkg07Reactivity03.commitO_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.commitO_done

/-- info: 'SvelteReactivity.Pkg07Reactivity03.goO_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.goO_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity03.settle_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.settle_done

/-- info: 'SvelteReactivity.Pkg07Reactivity03.runOp_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.runOp_top

/-- info: 'SvelteReactivity.Pkg07Reactivity03.oreach_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.oreach_top

/-- info: 'SvelteReactivity.Pkg07Reactivity03.ops_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.ops_ver

/-- info: 'SvelteReactivity.Pkg07Reactivity03.goO_flush_empty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.goO_flush_empty

/-- info: 'SvelteReactivity.Pkg07Reactivity03.flush_settles_o' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.flush_settles_o

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Ke.dk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Ke.dk

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Dk.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Dk.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity03.teardownE_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.teardownE_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity03.kill_dk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.kill_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Same.dk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Same.dk

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Same.dk'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Same.dk'

/-- info: 'SvelteReactivity.Pkg07Reactivity03.startRun_ev'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.startRun_ev'

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Same.startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Same.startRun

/-- info: 'SvelteReactivity.Pkg07Reactivity03.same_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.same_stable

/-- info: 'SvelteReactivity.Pkg07Reactivity03.keeps_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.keeps_running

/-- info: 'SvelteReactivity.Pkg07Reactivity03.write_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.write_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity03.root_no_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.root_no_deps

/-- info: 'SvelteReactivity.Pkg07Reactivity03.root_teardown_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.root_teardown_kept

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Before.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Before.left

/-- info: 'SvelteReactivity.Pkg07Reactivity03.rerun_teardowns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.rerun_teardowns

/-- info: 'SvelteReactivity.Pkg07Reactivity03.Examples.g_acyclic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity03.Examples.g_acyclic
