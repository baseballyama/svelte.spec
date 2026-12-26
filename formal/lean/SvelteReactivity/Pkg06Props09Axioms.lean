/-
  Annex D.1, package 06-props-09 (sec-inspect-rune-client, sec-inspect-trace-runtime): axiom audit of the theorems of
  `Pkg06Props09*.lean`. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The
  checks of `Pkg06Props09Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg06Props09Examples

/-- info: 'SvelteReactivity.Pkg06Props09.Silent.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Silent.refl

/-- info: 'SvelteReactivity.Pkg06Props09.Silent.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Silent.trans

/-- info: 'SvelteReactivity.Pkg06Props09.Silent.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Silent.same

/-- info: 'SvelteReactivity.Pkg06Props09.Silent.event' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Silent.event

/-- info: 'SvelteReactivity.Pkg06Props09.Off.lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Off.lt

/-- info: 'SvelteReactivity.Pkg06Props09.Off.clean' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Off.clean

/-- info: 'SvelteReactivity.Pkg06Props09.of_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.of_ne

/-- info: 'SvelteReactivity.Pkg06Props09.runInsp_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.runInsp_silent

/-- info: 'SvelteReactivity.Pkg06Props09.after_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.after_silent

/-- info: 'SvelteReactivity.Pkg06Props09.evalInspect_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.evalInspect_silent

/-- info: 'SvelteReactivity.Pkg06Props09.evalInspect_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.evalInspect_length

/-- info: 'SvelteReactivity.Pkg06Props09.unlink_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.unlink_silent

/-- info: 'SvelteReactivity.Pkg06Props09.unlink_off' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.unlink_off

/-- info: 'SvelteReactivity.Pkg06Props09.srvStep_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.srvStep_of

/-- info: 'SvelteReactivity.Pkg06Props09.srvInspect_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.srvInspect_silent

/-- info: 'SvelteReactivity.Pkg06Props09.isDead_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.isDead_eq

/-- info: 'SvelteReactivity.Pkg06Props09.Under.alive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Under.alive

/-- info: 'SvelteReactivity.Pkg06Props09.Kept.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Kept.refl

/-- info: 'SvelteReactivity.Pkg06Props09.Kept.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Kept.trans

/-- info: 'SvelteReactivity.Pkg06Props09.Off.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Off.mono

/-- info: 'SvelteReactivity.Pkg06Props09.Under.pass' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Under.pass

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.trans

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.alive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.alive

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.same

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.refl

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.push

/-- info: 'SvelteReactivity.Pkg06Props09.upd_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.upd_get

/-- info: 'SvelteReactivity.Pkg06Props09.upd_w' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.upd_w

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.upd

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.attach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.attach

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.setTd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.setTd

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.detach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.detach

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.quiet

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.leave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.leave

/-- info: 'SvelteReactivity.Pkg06Props09.evalI_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.evalI_rel

/-- info: 'SvelteReactivity.Pkg06Props09.stopAll_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.stopAll_rel

/-- info: 'SvelteReactivity.Pkg06Props09.notify_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.notify_rel

/-- info: 'SvelteReactivity.Pkg06Props09.opS_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.opS_rel

/-- info: 'SvelteReactivity.Pkg06Props09.runPg_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.runPg_rel

/-- info: 'SvelteReactivity.Pkg06Props09.tear_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.tear_rel

/-- info: 'SvelteReactivity.Pkg06Props09.killAll_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.killAll_rel

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.stays_dead' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.stays_dead

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.isRoot' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.isRoot

/-- info: 'SvelteReactivity.Pkg06Props09.Rel.length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Rel.length

/-- info: 'SvelteReactivity.Pkg06Props09.killAll_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.killAll_dead

/-- info: 'SvelteReactivity.Pkg06Props09.mem_kids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.mem_kids

/-- info: 'SvelteReactivity.Pkg06Props09.below_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.below_off

/-- info: 'SvelteReactivity.Pkg06Props09.destroyS_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.destroyS_all

/-- info: 'SvelteReactivity.Pkg06Props09.runE_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.runE_after

/-- info: 'SvelteReactivity.Pkg06Props09.runE_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.runE_rel

/-- info: 'SvelteReactivity.Pkg06Props09.pass_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.pass_rel

/-- info: 'SvelteReactivity.Pkg06Props09.flushS_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.flushS_rel

/-- info: 'SvelteReactivity.Pkg06Props09.lowN_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.lowN_ok

/-- info: 'SvelteReactivity.Pkg06Props09.free_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.free_rel

/-- info: 'SvelteReactivity.Pkg06Props09.task_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.task_rel

/-- info: 'SvelteReactivity.Pkg06Props09.history_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.history_rel

/-- info: 'SvelteReactivity.Pkg06Props09.par_runInsp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.par_runInsp

/-- info: 'SvelteReactivity.Pkg06Props09.par_evalInspect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.par_evalInspect

/-- info: 'SvelteReactivity.Pkg06Props09.par_srvInspect' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.par_srvInspect

/-- info: 'SvelteReactivity.Pkg06Props09.Woven.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Woven.append

/-- info: 'SvelteReactivity.Pkg06Props09.Woven.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Woven.refl

/-- info: 'SvelteReactivity.Pkg06Props09.Woven.eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Woven.eq

/-- info: 'SvelteReactivity.Pkg06Props09.R.world' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.world

/-- info: 'SvelteReactivity.Pkg06Props09.R.par' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.par

/-- info: 'SvelteReactivity.Pkg06Props09.R.event' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.event

/-- info: 'SvelteReactivity.Pkg06Props09.R.upd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.upd

/-- info: 'SvelteReactivity.Pkg06Props09.R.push' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.push

/-- info: 'SvelteReactivity.Pkg06Props09.R.untr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.untr

/-- info: 'SvelteReactivity.Pkg06Props09.R.free' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.free

/-- info: 'SvelteReactivity.Pkg06Props09.R.enterDer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.enterDer

/-- info: 'SvelteReactivity.Pkg06Props09.R.calls' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.calls

/-- info: 'SvelteReactivity.Pkg06Props09.R.leave' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.leave

/-- info: 'SvelteReactivity.Pkg06Props09.R.newEffect' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.newEffect

/-- info: 'SvelteReactivity.Pkg06Props09.R.unlink' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.unlink

/-- info: 'SvelteReactivity.Pkg06Props09.R.enterEff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.enterEff

/-- info: 'SvelteReactivity.Pkg06Props09.R.commitEff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.commitEff

/-- info: 'SvelteReactivity.Pkg06Props09.R.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.keep

/-- info: 'SvelteReactivity.Pkg06Props09.R.nodes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.nodes

/-- info: 'SvelteReactivity.Pkg06Props09.R.mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.mem

/-- info: 'SvelteReactivity.Pkg06Props09.R.insps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.insps

/-- info: 'SvelteReactivity.Pkg06Props09.R.due' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.due

/-- info: 'SvelteReactivity.Pkg06Props09.R.kids' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.kids

/-- info: 'SvelteReactivity.Pkg06Props09.R.isRoot' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.isRoot

/-- info: 'SvelteReactivity.Pkg06Props09.R.isDead' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.isDead

/-- info: 'SvelteReactivity.Pkg06Props09.R.userAt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.userAt

/-- info: 'SvelteReactivity.Pkg06Props09.R.needs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.needs

/-- info: 'SvelteReactivity.Pkg06Props09.evalI_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.evalI_sim

/-- info: 'SvelteReactivity.Pkg06Props09.Labels.trivial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Labels.trivial

/-- info: 'SvelteReactivity.Pkg06Props09.U.map_mode' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.U.map_mode

/-- info: 'SvelteReactivity.Pkg06Props09.U.map_C' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.U.map_C

/-- info: 'SvelteReactivity.Pkg06Props09.U.map_T' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.U.map_T

/-- info: 'SvelteReactivity.Pkg06Props09.U.map_B' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.U.map_B

/-- info: 'SvelteReactivity.Pkg06Props09.stopAll_sim' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.stopAll_sim

/-- info: 'SvelteReactivity.Pkg06Props09.R.stops' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.stops

/-- info: 'SvelteReactivity.Pkg06Props09.notify_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.notify_sim

/-- info: 'SvelteReactivity.Pkg06Props09.opS_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.opS_sim

/-- info: 'SvelteReactivity.Pkg06Props09.runPg_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.runPg_sim

/-- info: 'SvelteReactivity.Pkg06Props09.killAll_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.killAll_sim

/-- info: 'SvelteReactivity.Pkg06Props09.tear_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.tear_sim

/-- info: 'SvelteReactivity.Pkg06Props09.destroyS_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.destroyS_sim

/-- info: 'SvelteReactivity.Pkg06Props09.runE_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.runE_sim

/-- info: 'SvelteReactivity.Pkg06Props09.pass_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.pass_sim

/-- info: 'SvelteReactivity.Pkg06Props09.flushS_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.flushS_sim

/-- info: 'SvelteReactivity.Pkg06Props09.lowN_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.lowN_sim

/-- info: 'SvelteReactivity.Pkg06Props09.history_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.history_sim

/-- info: 'SvelteReactivity.Pkg06Props09.count_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.count_out

/-- info: 'SvelteReactivity.Pkg06Props09.Counts.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Counts.nil

/-- info: 'SvelteReactivity.Pkg06Props09.Counts.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Counts.append

/-- info: 'SvelteReactivity.Pkg06Props09.Calls.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Calls.refl

/-- info: 'SvelteReactivity.Pkg06Props09.Calls.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Calls.trans

/-- info: 'SvelteReactivity.Pkg06Props09.Calls.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Calls.same

/-- info: 'SvelteReactivity.Pkg06Props09.Counts.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Counts.one

/-- info: 'SvelteReactivity.Pkg06Props09.upd_calls' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.upd_calls

/-- info: 'SvelteReactivity.Pkg06Props09.Calls.upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Calls.upd

/-- info: 'SvelteReactivity.Pkg06Props09.evalI_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.evalI_calls

/-- info: 'SvelteReactivity.Pkg06Props09.stopAll_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.stopAll_calls

/-- info: 'SvelteReactivity.Pkg06Props09.notify_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.notify_calls

/-- info: 'SvelteReactivity.Pkg06Props09.opS_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.opS_calls

/-- info: 'SvelteReactivity.Pkg06Props09.runPg_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.runPg_calls

/-- info: 'SvelteReactivity.Pkg06Props09.tear_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.tear_calls

/-- info: 'SvelteReactivity.Pkg06Props09.killAll_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.killAll_calls

/-- info: 'SvelteReactivity.Pkg06Props09.destroyS_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.destroyS_calls

/-- info: 'SvelteReactivity.Pkg06Props09.runE_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.runE_calls

/-- info: 'SvelteReactivity.Pkg06Props09.pass_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.pass_calls

/-- info: 'SvelteReactivity.Pkg06Props09.lowN_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.lowN_counted

/-- info: 'SvelteReactivity.Pkg06Props09.task_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.task_calls

/-- info: 'SvelteReactivity.Pkg06Props09.history_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.history_calls

/-- info: 'SvelteReactivity.Pkg06Props09.inspect_cong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.inspect_cong

/-- info: 'SvelteReactivity.Pkg06Props09.R.begin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.begin

/-- info: 'SvelteReactivity.Pkg06Props09.R.log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.log

/-- info: 'SvelteReactivity.Pkg06Props09.traced_cong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.traced_cong

/-- info: 'SvelteReactivity.Pkg06Props09.R.start' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.start

/-- info: 'SvelteReactivity.Pkg06Props09.R.eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.eq

/-- info: 'SvelteReactivity.Pkg06Props09.Task.any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Task.any

/-- info: 'SvelteReactivity.Pkg06Props09.production_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.production_step

/-- info: 'SvelteReactivity.Pkg06Props09.production' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.production

/-- info: 'SvelteReactivity.Pkg06Props09.evalInspect_value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.evalInspect_value

/-- info: 'SvelteReactivity.Pkg06Props09.srvStep_value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.srvStep_value

/-- info: 'SvelteReactivity.Pkg06Props09.inspect_value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.inspect_value

/-- info: 'SvelteReactivity.Pkg06Props09.inspect_value_anywhere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.inspect_value_anywhere

/-- info: 'SvelteReactivity.Pkg06Props09.inspect_orphan' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.inspect_orphan

/-- info: 'SvelteReactivity.Pkg06Props09.orphan_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.orphan_iff

/-- info: 'SvelteReactivity.Pkg06Props09.upd_rx' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.upd_rx

/-- info: 'SvelteReactivity.Pkg06Props09.unlink_h' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.unlink_h

/-- info: 'SvelteReactivity.Pkg06Props09.unlink_trace' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.unlink_trace

/-- info: 'SvelteReactivity.Pkg06Props09.unlink_reads' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.unlink_reads

/-- info: 'SvelteReactivity.Pkg06Props09.evalInspect_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.evalInspect_run

/-- info: 'SvelteReactivity.Pkg06Props09.evalI_rx' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.evalI_rx

/-- info: 'SvelteReactivity.Pkg06Props09.runPg_rx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.runPg_rx

/-- info: 'SvelteReactivity.Pkg06Props09.orphan_everywhere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.orphan_everywhere

/-- info: 'SvelteReactivity.Pkg06Props09.handler_orphan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.handler_orphan

/-- info: 'SvelteReactivity.Pkg06Props09.microtask_orphan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.microtask_orphan

/-- info: 'SvelteReactivity.Pkg06Props09.inspRun_starts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.inspRun_starts

/-- info: 'SvelteReactivity.Pkg06Props09.evalI_live' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.evalI_live

/-- info: 'SvelteReactivity.Pkg06Props09.inspect_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.inspect_valid

/-- info: 'SvelteReactivity.Pkg06Props09.init_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.init_valid

/-- info: 'SvelteReactivity.Pkg06Props09.inspect_under' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.inspect_under

/-- info: 'SvelteReactivity.Pkg06Props09.attach_under' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.attach_under

/-- info: 'SvelteReactivity.Pkg06Props09.destroyed_silent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.destroyed_silent

/-- info: 'SvelteReactivity.Pkg06Props09.inspect_destroy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.inspect_destroy

/-- info: 'SvelteReactivity.Pkg06Props09.Later.rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Later.rel

/-- info: 'SvelteReactivity.Pkg06Props09.inspect_lifetime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.inspect_lifetime

/-- info: 'SvelteReactivity.Pkg06Props09.inspect_failed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.inspect_failed

/-- info: 'SvelteReactivity.Pkg06Props09.stopAll_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.stopAll_dead

/-- info: 'SvelteReactivity.Pkg06Props09.callback_destroy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.callback_destroy

/-- info: 'SvelteReactivity.Pkg06Props09.notify_runDirty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.notify_runDirty

/-- info: 'SvelteReactivity.Pkg06Props09.opS_opStep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.opS_opStep

/-- info: 'SvelteReactivity.Pkg06Props09.destroy_then' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.destroy_then

/-- info: 'SvelteReactivity.Pkg06Props09.rerun_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.rerun_silent

/-- info: 'SvelteReactivity.Pkg06Props09.trace_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.trace_off

/-- info: 'SvelteReactivity.Pkg06Props09.trace_off_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.trace_off_call

/-- info: 'SvelteReactivity.Pkg06Props09.R.logl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.R.logl

/-- info: 'SvelteReactivity.Pkg06Props09.trace_exposed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.trace_exposed

/-- info: 'SvelteReactivity.Pkg06Props09.trace_back' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.trace_back

/-- info: 'SvelteReactivity.Pkg06Props09.trace_transparent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.trace_transparent

/-- info: 'SvelteReactivity.Pkg06Props09.stopAll_reads' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.stopAll_reads

/-- info: 'SvelteReactivity.Pkg06Props09.notify_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.notify_reads

/-- info: 'SvelteReactivity.Pkg06Props09.opS_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.opS_reads

/-- info: 'SvelteReactivity.Pkg06Props09.evalI_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.evalI_quiet

/-- info: 'SvelteReactivity.Pkg06Props09.untracked_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.untracked_reads

/-- info: 'SvelteReactivity.Pkg06Props09.runPg_done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.runPg_done

/-- info: 'SvelteReactivity.Pkg06Props09.label_untracked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.label_untracked

/-- info: 'SvelteReactivity.Pkg06Props09.label_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.label_count

/-- info: 'SvelteReactivity.Pkg06Props09.trace_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.trace_silent

/-- info: 'SvelteReactivity.Pkg06Props09.body_logged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.body_logged

/-- info: 'SvelteReactivity.Pkg06Props09.label_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.label_once

/-- info: 'SvelteReactivity.Pkg06Props09.Returns.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Returns.run

/-- info: 'SvelteReactivity.Pkg06Props09.label_async' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.label_async

/-- info: 'SvelteReactivity.Pkg06Props09.Examples.evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Examples.evaluated

/-- info: 'SvelteReactivity.Pkg06Props09.Examples.below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Examples.below

/-- info: 'SvelteReactivity.Pkg06Props09.Examples.unmounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Examples.unmounted

/-- info: 'SvelteReactivity.Pkg06Props09.Examples.below2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Examples.below2

/-- info: 'SvelteReactivity.Pkg06Props09.Examples.label_obeys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Examples.label_obeys

/-- info: 'SvelteReactivity.Pkg06Props09.Examples.mark_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Examples.mark_nil

/-- info: 'SvelteReactivity.Pkg06Props09.Examples.read_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Examples.read_untracked

/-- info: 'SvelteReactivity.Pkg06Props09.Examples.label_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Examples.label_neutral

/-- info: 'SvelteReactivity.Pkg06Props09.Examples.callIt_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Examples.callIt_labels

/-- info: 'SvelteReactivity.Pkg06Props09.Examples.B_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props09.Examples.B_labels
