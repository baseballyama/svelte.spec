/-
  Annex D.1, package 07-reactivity-05: the axioms of every theorem of the `Pkg07Reactivity05` modules. Only `propext`,
  `Classical.choice` and `Quot.sound` are allowed (formal/lean/README.md).
-/
import SvelteReactivity.Pkg07Reactivity05Machine
import SvelteReactivity.Pkg07Reactivity05Runs
import SvelteReactivity.Pkg07Reactivity05Signals
import SvelteReactivity.Pkg07Reactivity05Micro
import SvelteReactivity.Pkg07Reactivity05Go
import SvelteReactivity.Pkg07Reactivity05History
import SvelteReactivity.Pkg07Reactivity05Keep
import SvelteReactivity.Pkg07Reactivity05Flush
import SvelteReactivity.Pkg07Reactivity05Reqs
import SvelteReactivity.Pkg07Reactivity05Command
import SvelteReactivity.Pkg07Reactivity05Examples

/-- info: 'SvelteReactivity.Pkg07Reactivity05.emit_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.emit_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.setE_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.setE_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.setD_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.setD_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.top_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.top_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.setSrc_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.setSrc_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.assignSrc_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.assignSrc_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.addOwned_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.addOwned_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.newEff_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.newEff_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.attach_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.attach_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.pushD_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.pushD_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.pushE_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.pushE_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.abortCtl_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.abortCtl_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.abortIf_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.abortIf_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.abortTop_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.abortTop_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.addListener_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.addListener_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.commitE_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.commitE_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.commitD_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.commitD_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.popRun_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.popRun_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.setVal_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.setVal_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.storeD_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.storeD_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.inertD_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.inertD_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.setClean_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.setClean_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.addReact_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.addReact_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.addReacts_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.addReacts_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.delReact_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.delReact_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.staleIf_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.staleIf_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.staleLate_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.staleLate_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.cutRun_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.cutRun_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.disconnect_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.disconnect_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.connect_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.connect_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.takeTd_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.takeTd_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.suspE_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.suspE_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.clearKids_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.clearKids_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.beginDestroy_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.beginDestroy_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.detach_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.detach_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.clearDeps_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.clearDeps_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.markDead_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.markDead_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.popOwned_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.popOwned_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.catchB_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.catchB_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.beginRound_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.beginRound_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.endTrav_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.endTrav_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.endFlush_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.endFlush_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.reach_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.reach_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.finish_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.finish_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.callD_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.callD_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.popD_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.popD_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.popE_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.popE_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.abortLate_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.abortLate_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Top.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Top.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Top.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Top.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Top.onTop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Top.onTop

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Rel.eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Rel.eq

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Rel.top' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Rel.top

/-- info: 'SvelteReactivity.Pkg07Reactivity05.RunsOk.eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.RunsOk.eq

/-- info: 'SvelteReactivity.Pkg07Reactivity05.andThen_runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.andThen_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.andThen_top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.andThen_top

/-- info: 'SvelteReactivity.Pkg07Reactivity05.note_keeps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.note_keeps

/-- info: 'SvelteReactivity.Pkg07Reactivity05.stamp_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.stamp_keeps

/-- info: 'SvelteReactivity.Pkg07Reactivity05.track_top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.track_top

/-- info: 'SvelteReactivity.Pkg07Reactivity05.stampS_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.stampS_top

/-- info: 'SvelteReactivity.Pkg07Reactivity05.ownS_top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.ownS_top

/-- info: 'SvelteReactivity.Pkg07Reactivity05.newSrc_top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.newSrc_top

/-- info: 'SvelteReactivity.Pkg07Reactivity05.newDer_top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.newDer_top

/-- info: 'SvelteReactivity.Pkg07Reactivity05.getSig_top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.getSig_top

/-- info: 'SvelteReactivity.Pkg07Reactivity05.execB_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.execB_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.getB_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.getB_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.top_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.top_cons

/-- info: 'SvelteReactivity.Pkg07Reactivity05.handled_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.handled_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.settleD_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.settleD_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.settleE_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.settleE_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.evalTail_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.evalTail_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.evalB_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.evalB_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.runTail_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.runTail_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.runGo_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.runGo_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.runB_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.runB_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.suspB_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.suspB_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.dropB_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.dropB_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.body_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.body_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.go_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.go_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.go_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.go_silent

/-- info: 'SvelteReactivity.Pkg07Reactivity05.go_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.go_top

/-- info: 'SvelteReactivity.Pkg07Reactivity05.snoc_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.snoc_split

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Good.snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Good.snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity05.cutBy_snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.cutBy_snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity05.mem_snoc_sig' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.mem_snoc_sig

/-- info: 'SvelteReactivity.Pkg07Reactivity05.mem_snoc_fin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.mem_snoc_fin

/-- info: 'SvelteReactivity.Pkg07Reactivity05.ab_snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.ab_snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Sound.emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Sound.emit

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Fine.of_dull' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Fine.of_dull

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Sound.dull' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Sound.dull

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Sound.all_aborted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Sound.all_aborted

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Sound.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Sound.push

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Sound.top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Sound.top

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Sound.finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Sound.finish

/-- info: 'SvelteReactivity.Pkg07Reactivity05.key_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.key_unique

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Sound.no_sig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Sound.no_sig

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Sound.newSig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Sound.newSig

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Sound.oldSig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Sound.oldSig

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Sound.pop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Sound.pop

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Sound.drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Sound.drop

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Sound.abort' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Sound.abort

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Sound.disc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Sound.disc

/-- info: 'SvelteReactivity.Pkg07Reactivity05.EKeep.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.EKeep.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity05.plain_dull' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.plain_dull

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Mic.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Mic.one

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Steps.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Steps.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Steps.up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Steps.up

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Steps.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Steps.keep

/-- info: 'SvelteReactivity.Pkg07Reactivity05.view_ext' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.view_ext

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.view' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.view

/-- info: 'SvelteReactivity.Pkg07Reactivity05.InvE.ben' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.InvE.ben

/-- info: 'SvelteReactivity.Pkg07Reactivity05.InvE.setE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.InvE.setE

/-- info: 'SvelteReactivity.Pkg07Reactivity05.InvE.setD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.InvE.setD

/-- info: 'SvelteReactivity.Pkg07Reactivity05.emit_view' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.emit_view

/-- info: 'SvelteReactivity.Pkg07Reactivity05.InvE.emit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.InvE.emit

/-- info: 'SvelteReactivity.Pkg07Reactivity05.ctlOf_setD_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.ctlOf_setD_same

/-- info: 'SvelteReactivity.Pkg07Reactivity05.ctlOf_setE_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.ctlOf_setE_same

/-- info: 'SvelteReactivity.Pkg07Reactivity05.view_setE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.view_setE

/-- info: 'SvelteReactivity.Pkg07Reactivity05.view_setD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.view_setD

/-- info: 'SvelteReactivity.Pkg07Reactivity05.InvE.setD'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.InvE.setD'

/-- info: 'SvelteReactivity.Pkg07Reactivity05.evaluating_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.evaluating_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity05.mic_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.mic_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Steps.inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Steps.inv

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ext.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ext.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ext.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ext.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ext.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ext.of_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ext.one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ext.one

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ext.mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ext.mem

/-- info: 'SvelteReactivity.Pkg07Reactivity05.New.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.New.right

/-- info: 'SvelteReactivity.Pkg07Reactivity05.New.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.New.left

/-- info: 'SvelteReactivity.Pkg07Reactivity05.New.split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.New.split

/-- info: 'SvelteReactivity.Pkg07Reactivity05.New.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.New.one

/-- info: 'SvelteReactivity.Pkg07Reactivity05.New.eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.New.eq

/-- info: 'SvelteReactivity.Pkg07Reactivity05.New.no' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.New.no

/-- info: 'SvelteReactivity.Pkg07Reactivity05.New.log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.New.log

/-- info: 'SvelteReactivity.Pkg07Reactivity05.emit_log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.emit_log

/-- info: 'SvelteReactivity.Pkg07Reactivity05.setVal_log' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.setVal_log

/-- info: 'SvelteReactivity.Pkg07Reactivity05.abortCtl_log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.abortCtl_log

/-- info: 'SvelteReactivity.Pkg07Reactivity05.mic_log' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.mic_log

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Steps.ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Steps.ext

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Cause.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Cause.right

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Cause.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Cause.left

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Did.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Did.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Did.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Did.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Did.up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Did.up

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Did.weak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Did.weak

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Did.absorb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Did.absorb

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Did.next' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Did.next

/-- info: 'SvelteReactivity.Pkg07Reactivity05.DidE.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.DidE.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity05.DidE.next' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.DidE.next

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Did.mic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Did.mic

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Did.ben' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Did.ben

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Did.emit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Did.emit

/-- info: 'SvelteReactivity.Pkg07Reactivity05.log_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.log_ne

/-- info: 'SvelteReactivity.Pkg07Reactivity05.log_ne'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.log_ne'

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity05.EKeep.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.EKeep.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.setE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.setE

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.setD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.setD

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.runs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.runs

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.top' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.top

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.track' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.track

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.stamp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.stamp

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.own' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.own

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.newSrc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.newSrc

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.newDer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.newDer

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.attach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.attach

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.addOwned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.addOwned

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.addListener' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.addListener

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.addReact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.addReact

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.addReacts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.addReacts

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.commitD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.commitD

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ben.views' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ben.views

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Active.top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Active.top

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Active.none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Active.none

/-- info: 'SvelteReactivity.Pkg07Reactivity05.mic_nd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.mic_nd

/-- info: 'SvelteReactivity.Pkg07Reactivity05.mic_dying' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.mic_dying

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Steps.dying' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Steps.dying

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Steps.nd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Steps.nd

/-- info: 'SvelteReactivity.Pkg07Reactivity05.RecOk.d' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.RecOk.d

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Did.andThen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Did.andThen

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_connect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_connect

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_assign

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_abortIf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_abortIf

/-- info: 'SvelteReactivity.Pkg07Reactivity05.abortCtl_ctlOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.abortCtl_ctlOf

/-- info: 'SvelteReactivity.Pkg07Reactivity05.abortIf_ctlOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.abortIf_ctlOf

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_execB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_execB

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_getB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_getB

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_updateB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_updateB

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_handled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_handled

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_settleD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_settleD

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_settleE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_settleE

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_late' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_late

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_staleLate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_staleLate

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_evalTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_evalTail

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_evalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_evalB

/-- info: 'SvelteReactivity.Pkg07Reactivity05.DidE.andThen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.DidE.andThen

/-- info: 'SvelteReactivity.Pkg07Reactivity05.ready_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.ready_spec

/-- info: 'SvelteReactivity.Pkg07Reactivity05.abortIf_eff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.abortIf_eff

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_runTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_runTail

/-- info: 'SvelteReactivity.Pkg07Reactivity05.run_push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.run_push

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_runGo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_runGo

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_runB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_runB

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_takeTd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_takeTd

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_suspE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_suspE

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_suspB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_suspB

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_staleIf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_staleIf

/-- info: 'SvelteReactivity.Pkg07Reactivity05.staleIf_redo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.staleIf_redo

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_dropB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_dropB

/-- info: 'SvelteReactivity.Pkg07Reactivity05.did_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.did_body

/-- info: 'SvelteReactivity.Pkg07Reactivity05.andThen_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.andThen_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity05.destroy_dead' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.destroy_dead

/-- info: 'SvelteReactivity.Pkg07Reactivity05.go_did' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.go_did

/-- info: 'SvelteReactivity.Pkg07Reactivity05.init_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.init_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity05.pause_eff' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.pause_eff

/-- info: 'SvelteReactivity.Pkg07Reactivity05.pause_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.pause_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity05.step_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.step_rest

/-- info: 'SvelteReactivity.Pkg07Reactivity05.steps_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.steps_rest

/-- info: 'SvelteReactivity.Pkg07Reactivity05.history_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.history_rest

/-- info: 'SvelteReactivity.Pkg07Reactivity05.go_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.go_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity05.signal_returns' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.signal_returns

/-- info: 'SvelteReactivity.Pkg07Reactivity05.aborted_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.aborted_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity05.same_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.same_run

/-- info: 'SvelteReactivity.Pkg07Reactivity05.current_not_aborted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.current_not_aborted

/-- info: 'SvelteReactivity.Pkg07Reactivity05.rerun_aborts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.rerun_aborts

/-- info: 'SvelteReactivity.Pkg07Reactivity05.disconnected_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.disconnected_aborted

/-- info: 'SvelteReactivity.Pkg07Reactivity05.disconnect_state' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.disconnect_state

/-- info: 'SvelteReactivity.Pkg07Reactivity05.disconnect_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.disconnect_now

/-- info: 'SvelteReactivity.Pkg07Reactivity05.mic_stale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.mic_stale

/-- info: 'SvelteReactivity.Pkg07Reactivity05.steps_stale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.steps_stale

/-- info: 'SvelteReactivity.Pkg07Reactivity05.step_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.step_stale

/-- info: 'SvelteReactivity.Pkg07Reactivity05.step_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.step_ext

/-- info: 'SvelteReactivity.Pkg07Reactivity05.steps_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.steps_ext

/-- info: 'SvelteReactivity.Pkg07Reactivity05.stays_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.stays_stale

/-- info: 'SvelteReactivity.Pkg07Reactivity05.go_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.go_ext

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Redo.next' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Redo.next

/-- info: 'SvelteReactivity.Pkg07Reactivity05.mic_redo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.mic_redo

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Steps.redo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Steps.redo

/-- info: 'SvelteReactivity.Pkg07Reactivity05.step_redo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.step_redo

/-- info: 'SvelteReactivity.Pkg07Reactivity05.history_redo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.history_redo

/-- info: 'SvelteReactivity.Pkg07Reactivity05.disconnected_dirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.disconnected_dirty

/-- info: 'SvelteReactivity.Pkg07Reactivity05.evalD_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.evalD_calls

/-- info: 'SvelteReactivity.Pkg07Reactivity05.stale_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.stale_read

/-- info: 'SvelteReactivity.Pkg07Reactivity05.aborted_why' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.aborted_why

/-- info: 'SvelteReactivity.Pkg07Reactivity05.reevaluation_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.reevaluation_keeps

/-- info: 'SvelteReactivity.Pkg07Reactivity05.teardown_untracked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.teardown_untracked

/-- info: 'SvelteReactivity.Pkg07Reactivity05.deps_are_reads' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.deps_are_reads

/-- info: 'SvelteReactivity.Pkg07Reactivity05.teardown_read_src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.teardown_read_src

/-- info: 'SvelteReactivity.Pkg07Reactivity05.ELess.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.ELess.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity05.ELess.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.ELess.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity05.EKeep.less' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.EKeep.less

/-- info: 'SvelteReactivity.Pkg07Reactivity05.mic_eff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.mic_eff

/-- info: 'SvelteReactivity.Pkg07Reactivity05.mic_running' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.mic_running

/-- info: 'SvelteReactivity.Pkg07Reactivity05.mic_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.mic_ne

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Steps.ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Steps.ne

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Started.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Started.right

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Started.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Started.left

/-- info: 'SvelteReactivity.Pkg07Reactivity05.steps_less' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.steps_less

/-- info: 'SvelteReactivity.Pkg07Reactivity05.steps_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.steps_new

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Inv.alive_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Inv.alive_lt

/-- info: 'SvelteReactivity.Pkg07Reactivity05.steps_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.steps_fresh

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Inv.not_running' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Inv.not_running

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Inv.susp_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Inv.susp_lt

/-- info: 'SvelteReactivity.Pkg07Reactivity05.dead_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.dead_mono

/-- info: 'SvelteReactivity.Pkg07Reactivity05.owned_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.owned_mono

/-- info: 'SvelteReactivity.Pkg07Reactivity05.go_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.go_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity05.abort_new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.abort_new

/-- info: 'SvelteReactivity.Pkg07Reactivity05.suspend_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.suspend_turn

/-- info: 'SvelteReactivity.Pkg07Reactivity05.suspended_teardown_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.suspended_teardown_reads

/-- info: 'SvelteReactivity.Pkg07Reactivity05.suspend_skip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.suspend_skip

/-- info: 'SvelteReactivity.Pkg07Reactivity05.suspend_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.suspend_all

/-- info: 'SvelteReactivity.Pkg07Reactivity05.disconnect_suspends' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.disconnect_suspends

/-- info: 'SvelteReactivity.Pkg07Reactivity05.resume_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.resume_one

/-- info: 'SvelteReactivity.Pkg07Reactivity05.resume_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.resume_all

/-- info: 'SvelteReactivity.Pkg07Reactivity05.reconnect_resumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.reconnect_resumes

/-- info: 'SvelteReactivity.Pkg07Reactivity05.read_resumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.read_resumes

/-- info: 'SvelteReactivity.Pkg07Reactivity05.mic_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.mic_grow

/-- info: 'SvelteReactivity.Pkg07Reactivity05.steps_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.steps_grow

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Quiet.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Quiet.split

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Quiet.not_started' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Quiet.not_started

/-- info: 'SvelteReactivity.Pkg07Reactivity05.not_running_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.not_running_nil

/-- info: 'SvelteReactivity.Pkg07Reactivity05.quiet_less' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.quiet_less

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Done.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Done.keep

/-- info: 'SvelteReactivity.Pkg07Reactivity05.check_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.check_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity05.tear_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.tear_none

/-- info: 'SvelteReactivity.Pkg07Reactivity05.dirty_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.dirty_quiet

/-- info: 'SvelteReactivity.Pkg07Reactivity05.visit_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.visit_done

/-- info: 'SvelteReactivity.Pkg07Reactivity05.users_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.users_done

/-- info: 'SvelteReactivity.Pkg07Reactivity05.code_coll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.code_coll

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Seen.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Seen.keep

/-- info: 'SvelteReactivity.Pkg07Reactivity05.reach_done' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.reach_done

/-- info: 'SvelteReactivity.Pkg07Reactivity05.reach_seen' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.reach_seen

/-- info: 'SvelteReactivity.Pkg07Reactivity05.reach_coll' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.reach_coll

/-- info: 'SvelteReactivity.Pkg07Reactivity05.reach_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.reach_user

/-- info: 'SvelteReactivity.Pkg07Reactivity05.trav_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.trav_seen

/-- info: 'SvelteReactivity.Pkg07Reactivity05.round_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.round_done

/-- info: 'SvelteReactivity.Pkg07Reactivity05.flush_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.flush_done

/-- info: 'SvelteReactivity.Pkg07Reactivity05.listener_write' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.listener_write

/-- info: 'SvelteReactivity.Pkg07Reactivity05.assign_newer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.assign_newer

/-- info: 'SvelteReactivity.Pkg07Reactivity05.mic_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.mic_ver

/-- info: 'SvelteReactivity.Pkg07Reactivity05.steps_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.steps_ver

/-- info: 'SvelteReactivity.Pkg07Reactivity05.write_flushed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.write_flushed

/-- info: 'SvelteReactivity.Pkg07Reactivity05.read_records' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.read_records

/-- info: 'SvelteReactivity.Pkg07Reactivity05.read_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.read_kept

/-- info: 'SvelteReactivity.Pkg07Reactivity05.commit_version' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.commit_version

/-- info: 'SvelteReactivity.Pkg07Reactivity05.outdated_flushed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.outdated_flushed

/-- info: 'SvelteReactivity.Pkg07Reactivity05.history_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.history_ver

/-- info: 'SvelteReactivity.Pkg07Reactivity05.create_lazy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.create_lazy

/-- info: 'SvelteReactivity.Pkg07Reactivity05.inert_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.inert_step

/-- info: 'SvelteReactivity.Pkg07Reactivity05.self_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.self_step

/-- info: 'SvelteReactivity.Pkg07Reactivity05.boundary_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.boundary_step

/-- info: 'SvelteReactivity.Pkg07Reactivity05.boundary_incomplete' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.boundary_incomplete

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Cmd.runOps_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Cmd.runOps_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ex.connected_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ex.connected_rest

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ex.disconnected_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ex.disconnected_rest

/-- info: 'SvelteReactivity.Pkg07Reactivity05.Ex.requested_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity05.Ex.requested_inv
