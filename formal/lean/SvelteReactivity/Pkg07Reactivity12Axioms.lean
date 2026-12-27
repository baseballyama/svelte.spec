/-
  Annex D.1, package 07-reactivity-12: the axioms of every theorem of the `Pkg07Reactivity12` modules. Only `propext`,
  `Classical.choice` and `Quot.sound` are allowed (formal/lean/README.md).
-/
import SvelteReactivity.Pkg07Reactivity12Machine
import SvelteReactivity.Pkg07Reactivity12Signals
import SvelteReactivity.Pkg07Reactivity12Go
import SvelteReactivity.Pkg07Reactivity12Reqs
import SvelteReactivity.Pkg07Reactivity12Command
import SvelteReactivity.Pkg07Reactivity12Examples

/-- info: 'SvelteReactivity.Pkg07Reactivity12.goodLog_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.goodLog_nil

/-- info: 'SvelteReactivity.Pkg07Reactivity12.goodLog_snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.goodLog_snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity12.Inv.past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.Inv.past

/-- info: 'SvelteReactivity.Pkg07Reactivity12.ab_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.ab_snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity12.gone_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.gone_snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_quiet

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_abort

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_push

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_sigOld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_sigOld

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_sigNew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_sigNew

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_fin

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_keep

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_kill

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_late

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_td' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_td

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_setTd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_setTd

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_dead

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_kid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_kid

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_newE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_newE

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inv_newD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inv_newD

/-- info: 'SvelteReactivity.Pkg07Reactivity12.init_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.init_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity12.step_ite' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.step_ite

/-- info: 'SvelteReactivity.Pkg07Reactivity12.step_ite1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.step_ite1

/-- info: 'SvelteReactivity.Pkg07Reactivity12.Ok.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.Ok.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity12.Ok.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.Ok.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity12.Step.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.Step.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity12.Step.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.Step.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity12.step_then' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.step_then

/-- info: 'SvelteReactivity.Pkg07Reactivity12.after' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.after

/-- info: 'SvelteReactivity.Pkg07Reactivity12.shape_view' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.shape_view

/-- info: 'SvelteReactivity.Pkg07Reactivity12.step_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.step_view

/-- info: 'SvelteReactivity.Pkg07Reactivity12.step_ev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.step_ev

/-- info: 'SvelteReactivity.Pkg07Reactivity12.step_emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.step_emit

/-- info: 'SvelteReactivity.Pkg07Reactivity12.emit_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.emit_after

/-- info: 'SvelteReactivity.Pkg07Reactivity12.view_setE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.view_setE

/-- info: 'SvelteReactivity.Pkg07Reactivity12.view_setD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.view_setD

/-- info: 'SvelteReactivity.Pkg07Reactivity12.view_top' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.view_top

/-- info: 'SvelteReactivity.Pkg07Reactivity12.step_setE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.step_setE

/-- info: 'SvelteReactivity.Pkg07Reactivity12.step_setD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.step_setD

/-- info: 'SvelteReactivity.Pkg07Reactivity12.track_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.track_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.stampS_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.stampS_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.ownS_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.ownS_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.assignSrc_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.assignSrc_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.newSrc_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.newSrc_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.newDer_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.newDer_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.addOwned_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.addOwned_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.newEff_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.newEff_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.attach_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.attach_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.view_abortIf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.view_abortIf

/-- info: 'SvelteReactivity.Pkg07Reactivity12.abortIf_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.abortIf_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.abortIf_ctl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.abortIf_ctl

/-- info: 'SvelteReactivity.Pkg07Reactivity12.abortIf_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.abortIf_same

/-- info: 'SvelteReactivity.Pkg07Reactivity12.abortIf_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.abortIf_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity12.startE_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.startE_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity12.startD_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.startD_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity12.getSig_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.getSig_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.addListener_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.addListener_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.finish_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.finish_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity12.view_setCtl_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.view_setCtl_none

/-- info: 'SvelteReactivity.Pkg07Reactivity12.view_setCtl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.view_setCtl

/-- info: 'SvelteReactivity.Pkg07Reactivity12.endRun_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.endRun_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity12.view_setTd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.view_setTd

/-- info: 'SvelteReactivity.Pkg07Reactivity12.endE_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.endE_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity12.busy_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.busy_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.setVal_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.setVal_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.storeD_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.storeD_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.addReact_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.addReact_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.addReacts_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.addReacts_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.staleIf_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.staleIf_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.staleLate_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.staleLate_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.cutRun_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.cutRun_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.disconnect_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.disconnect_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.connect_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.connect_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.takeTd_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.takeTd_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.suspE_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.suspE_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.beginDestroy_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.beginDestroy_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.takeKid_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.takeKid_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.markDead_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.markDead_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.catchB_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.catchB_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.view_pause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.view_pause

/-- info: 'SvelteReactivity.Pkg07Reactivity12.here_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.here_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.here_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.here_none

/-- info: 'SvelteReactivity.Pkg07Reactivity12.nestedB_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.nestedB_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.execB_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.execB_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.getB_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.getB_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.updateB_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.updateB_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.handled_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.handled_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity12.settleD_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.settleD_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.settleE_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.settleE_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.evalTail_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.evalTail_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity12.evalB_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.evalB_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.runTail_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.runTail_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity12.runGo_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.runGo_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.runB_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.runB_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.suspB_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.suspB_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.dropB_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.dropB_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.dirtyB_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.dirtyB_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.runDirty_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.runDirty_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.body_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.go_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.go_step

/-- info: 'SvelteReactivity.Pkg07Reactivity12.step_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.step_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity12.steps_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.steps_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity12.hist_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.hist_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity12.hist_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.hist_good

/-- info: 'SvelteReactivity.Pkg07Reactivity12.runs_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.runs_end

/-- info: 'SvelteReactivity.Pkg07Reactivity12.same_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.same_run

/-- info: 'SvelteReactivity.Pkg07Reactivity12.current_not_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.current_not_aborted

/-- info: 'SvelteReactivity.Pkg07Reactivity12.aborted_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.aborted_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity12.signal_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.signal_returns

/-- info: 'SvelteReactivity.Pkg07Reactivity12.started_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.started_effect

/-- info: 'SvelteReactivity.Pkg07Reactivity12.started_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.started_derived

/-- info: 'SvelteReactivity.Pkg07Reactivity12.rerun_aborts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.rerun_aborts

/-- info: 'SvelteReactivity.Pkg07Reactivity12.reevaluation_aborts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.reevaluation_aborts

/-- info: 'SvelteReactivity.Pkg07Reactivity12.inner_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.inner_aborted

/-- info: 'SvelteReactivity.Pkg07Reactivity12.child_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.child_aborted

/-- info: 'SvelteReactivity.Pkg07Reactivity12.teardown_after_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.teardown_after_abort

/-- info: 'SvelteReactivity.Pkg07Reactivity12.own_run_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.own_run_aborted

/-- info: 'SvelteReactivity.Pkg07Reactivity12.gone_not_started' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.gone_not_started

/-- info: 'SvelteReactivity.Pkg07Reactivity12.takeKid_log' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.takeKid_log

/-- info: 'SvelteReactivity.Pkg07Reactivity12.child_abort_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.child_abort_first

/-- info: 'SvelteReactivity.Pkg07Reactivity12.children_taken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.children_taken

/-- info: 'SvelteReactivity.Pkg07Reactivity12.rerun_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.rerun_children

/-- info: 'SvelteReactivity.Pkg07Reactivity12.destroy_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.destroy_children

/-- info: 'SvelteReactivity.Pkg07Reactivity12.endRun_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.endRun_dead

/-- info: 'SvelteReactivity.Pkg07Reactivity12.destroyed_during_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.destroyed_during_run

/-- info: 'SvelteReactivity.Pkg07Reactivity12.Cmd.runOps_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.Cmd.runOps_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity12.Began.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.Began.mono

/-- info: 'SvelteReactivity.Pkg07Reactivity12.Inv.began' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.Inv.began

/-- info: 'SvelteReactivity.Pkg07Reactivity12.Inv.began_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.Inv.began_lt

/-- info: 'SvelteReactivity.Pkg07Reactivity12.Inv.inner_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.Inv.inner_done

/-- info: 'SvelteReactivity.Pkg07Reactivity12.run_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.run_new

/-- info: 'SvelteReactivity.Pkg07Reactivity12.signal_in_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.signal_in_run

/-- info: 'SvelteReactivity.Pkg07Reactivity12.nested_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.nested_done

/-- info: 'SvelteReactivity.Pkg07Reactivity12.nested_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity12.nested_aborted
