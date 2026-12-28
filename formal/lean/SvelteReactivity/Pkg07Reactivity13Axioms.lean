/-
  Annex D.1, package 07-reactivity-13: the axioms of every theorem of the `Pkg07Reactivity13` modules. Only
  `propext`, `Classical.choice` and `Quot.sound` are allowed (formal/lean/README.md).
-/
import SvelteReactivity.Pkg07Reactivity13Machine
import SvelteReactivity.Pkg07Reactivity13Steps
import SvelteReactivity.Pkg07Reactivity13Fate
import SvelteReactivity.Pkg07Reactivity13Cover
import SvelteReactivity.Pkg07Reactivity13Inv
import SvelteReactivity.Pkg07Reactivity13Run
import SvelteReactivity.Pkg07Reactivity13Flow
import SvelteReactivity.Pkg07Reactivity13Walk
import SvelteReactivity.Pkg07Reactivity13GoInv
import SvelteReactivity.Pkg07Reactivity13Flush
import SvelteReactivity.Pkg07Reactivity13Vers
import SvelteReactivity.Pkg07Reactivity13Life
import SvelteReactivity.Pkg07Reactivity13Quiet
import SvelteReactivity.Pkg07Reactivity13
import SvelteReactivity.Pkg07Reactivity13Command
import SvelteReactivity.Pkg07Reactivity13Examples

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Same.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Same.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Same.cl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Same.cl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Same.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Same.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.running_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.running_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity13.status_nc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.status_nc

/-- info: 'SvelteReactivity.Pkg07Reactivity13.st_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.st_clean

/-- info: 'SvelteReactivity.Pkg07Reactivity13.status_br' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.status_br

/-- info: 'SvelteReactivity.Pkg07Reactivity13.K.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.K.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.K.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.K.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Step.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Step.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Step.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Step.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.step_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.step_of

/-- info: 'SvelteReactivity.Pkg07Reactivity13.step_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.step_q

/-- info: 'SvelteReactivity.Pkg07Reactivity13.fr_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.fr_same

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_step'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_step'

/-- info: 'SvelteReactivity.Pkg07Reactivity13.clean_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.clean_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.map_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.map_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.emit_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.emit_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.ensure_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.ensure_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.raiseTo_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.raiseTo_same

/-- info: 'SvelteReactivity.Pkg07Reactivity13.raiseTo_nd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.raiseTo_nd

/-- info: 'SvelteReactivity.Pkg07Reactivity13.addPair_nd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.addPair_nd

/-- info: 'SvelteReactivity.Pkg07Reactivity13.scheduleE_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.scheduleE_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upF_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upF_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markOne_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markOne_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.foldl_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.foldl_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.not_qt_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.not_qt_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.mem_affected'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.mem_affected'

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markAll_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markAll_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.addW_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.addW_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.wr_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.wr_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.wrFold_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.wrFold_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.ar_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.ar_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.act_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.act_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.wrL_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.wrL_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.d_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.d_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.asg_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.asg_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.record_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.record_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.rd_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.rd_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.isDirty_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.isDirty_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.isDirty_qt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.isDirty_qt

/-- info: 'SvelteReactivity.Pkg07Reactivity13.attach_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.attach_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.detach_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.detach_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.resched_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.resched_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.attachS_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.attachS_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.pauseE_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.pauseE_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.schedM_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.schedM_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.resumeE_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.resumeE_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Later.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Later.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Later.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Later.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.K.later' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.K.later

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Step.later' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Step.later

/-- info: 'SvelteReactivity.Pkg07Reactivity13.K.fate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.K.fate

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Step.fate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Step.fate

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Fate.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Fate.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Fate.started' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Fate.started

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Fate.weak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Fate.weak

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Fate.ask' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Fate.ask

/-- info: 'SvelteReactivity.Pkg07Reactivity13.climb_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.climb_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.sched_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.sched_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.resolveL_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.resolveL_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.openFold_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.openFold_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.openB_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.openB_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.recollect_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.recollect_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.fr_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.fr_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.commitB_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.commitB_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.tail_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.tail_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_other

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_fields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_fields

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_at' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_at

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_wf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_wf

/-- info: 'SvelteReactivity.Pkg07Reactivity13.wf_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.wf_q

/-- info: 'SvelteReactivity.Pkg07Reactivity13.K.q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.K.q

/-- info: 'SvelteReactivity.Pkg07Reactivity13.weaken_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.weaken_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.selfInv_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.selfInv_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.popRun_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.popRun_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity13.popRun_k' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.popRun_k

/-- info: 'SvelteReactivity.Pkg07Reactivity13.popRun_later' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.popRun_later

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Ends.then' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Ends.then

/-- info: 'SvelteReactivity.Pkg07Reactivity13.commit_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.commit_ends

/-- info: 'SvelteReactivity.Pkg07Reactivity13.raise_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.raise_step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.abrupt_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.abrupt_ends

/-- info: 'SvelteReactivity.Pkg07Reactivity13.abrupt_bad' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.abrupt_bad

/-- info: 'SvelteReactivity.Pkg07Reactivity13.tear_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.tear_none

/-- info: 'SvelteReactivity.Pkg07Reactivity13.tear_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.tear_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity13.tear_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.tear_later

/-- info: 'SvelteReactivity.Pkg07Reactivity13.deadOk_aux' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.deadOk_aux

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markDead_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markDead_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity13.startRun_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.startRun_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity13.create_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.create_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity13.live_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.live_of

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Good.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Good.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Good.step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Good.step

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Good.weak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Good.weak

/-- info: 'SvelteReactivity.Pkg07Reactivity13.K.exc'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.K.exc'

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Good.ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Good.ends

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Later.mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Later.mem

/-- info: 'SvelteReactivity.Pkg07Reactivity13.finish_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.finish_good

/-- info: 'SvelteReactivity.Pkg07Reactivity13.isDirty_back' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.isDirty_back

/-- info: 'SvelteReactivity.Pkg07Reactivity13.liveB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.liveB_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity13.go_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.go_good

/-- info: 'SvelteReactivity.Pkg07Reactivity13.shp_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.shp_some

/-- info: 'SvelteReactivity.Pkg07Reactivity13.shp_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.shp_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Open.live' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Open.live

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Open.up' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Open.up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Open.kid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Open.kid

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Due.lift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Due.lift

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Due.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Due.mono

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Rz.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Rz.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Seen.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Seen.of

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sh.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sh.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sh.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sh.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sh.stkE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sh.stkE

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sh.sact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sh.sact

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sh.tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sh.tree

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sh.ex' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sh.ex

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Fx.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Fx.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Fx.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Fx.same

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Fx.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Fx.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Fx.mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Fx.mem

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Fx.bs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Fx.bs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.que' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.que

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.weak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.weak

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.base' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.base

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.new'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.new'

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.cov

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.back' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.back

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.cl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.cl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.NC.ns' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.NC.ns

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.ns

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.val

/-- info: 'SvelteReactivity.Pkg07Reactivity13.nc_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.nc_congr

/-- info: 'SvelteReactivity.Pkg07Reactivity13.shp_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.shp_congr

/-- info: 'SvelteReactivity.Pkg07Reactivity13.up_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.up_q

/-- info: 'SvelteReactivity.Pkg07Reactivity13.ensure_cur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.ensure_cur

/-- info: 'SvelteReactivity.Pkg07Reactivity13.ensure_up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.ensure_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_sh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_sh

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_rest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_rest

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_eff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_eff

/-- info: 'SvelteReactivity.Pkg07Reactivity13.raiseTo_nc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.raiseTo_nc

/-- info: 'SvelteReactivity.Pkg07Reactivity13.nc_raise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.nc_raise

/-- info: 'SvelteReactivity.Pkg07Reactivity13.raise_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.raise_rec

/-- info: 'SvelteReactivity.Pkg07Reactivity13.addPair_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.addPair_mem

/-- info: 'SvelteReactivity.Pkg07Reactivity13.addPair_nc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.addPair_nc

/-- info: 'SvelteReactivity.Pkg07Reactivity13.scheduleE_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.scheduleE_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Ks.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Ks.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Ks.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Ks.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.arOk_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.arOk_congr

/-- info: 'SvelteReactivity.Pkg07Reactivity13.arOk_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.arOk_none

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.bd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.bd

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.lt

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.dp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.dp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.scheduleE_ks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.scheduleE_ks

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markOne_ks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markOne_ks

/-- info: 'SvelteReactivity.Pkg07Reactivity13.foldl_ks' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.foldl_ks

/-- info: 'SvelteReactivity.Pkg07Reactivity13.addW_ks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.addW_ks

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.mkd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.mkd

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.edg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.edg

/-- info: 'SvelteReactivity.Pkg07Reactivity13.inQ_mkd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.inQ_mkd

/-- info: 'SvelteReactivity.Pkg07Reactivity13.scheduleE_nu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.scheduleE_nu

/-- info: 'SvelteReactivity.Pkg07Reactivity13.scheduleE_mkd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.scheduleE_mkd

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markOne_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markOne_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.foldl_up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.foldl_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.mem_affected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.mem_affected

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markAll_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markAll_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.addW_up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.addW_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.d_up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.d_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.d_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.d_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.scheduleE_d' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.scheduleE_d

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markOne_d' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markOne_d

/-- info: 'SvelteReactivity.Pkg07Reactivity13.foldl_d' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.foldl_d

/-- info: 'SvelteReactivity.Pkg07Reactivity13.addW_d' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.addW_d

/-- info: 'SvelteReactivity.Pkg07Reactivity13.change_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.change_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.UpV.of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.UpV.of

/-- info: 'SvelteReactivity.Pkg07Reactivity13.UpV.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.UpV.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.UpV.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.UpV.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.UpV.of'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.UpV.of'

/-- info: 'SvelteReactivity.Pkg07Reactivity13.wr_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.wr_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.wrFold_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.wrFold_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.ar_up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.ar_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.wrL_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.wrL_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.get_frame'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.get_frame'

/-- info: 'SvelteReactivity.Pkg07Reactivity13.asg_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.asg_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.rd_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.rd_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.up_eff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.up_eff

/-- info: 'SvelteReactivity.Pkg07Reactivity13.tear_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.tear_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Cov.weak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Cov.weak

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Tree.weak' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Tree.weak

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Inv.weak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Inv.weak

/-- info: 'SvelteReactivity.Pkg07Reactivity13.UpV.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.UpV.inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Ctx.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Ctx.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Ctx.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Ctx.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Up.ctx' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Up.ctx

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.back' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.back

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.open'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.open'

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.br' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.br

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.nc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.nc

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.below' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.below

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.ex' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.ex

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.que' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.que

/-- info: 'SvelteReactivity.Pkg07Reactivity13.arOk_br' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.arOk_br

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.vl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.vl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.bat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.bat

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.fq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.fq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.ctx' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.ctx

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.cov' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.cov

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Sp.inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Sp.inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_sp' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_sp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_kids_sp' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_kids_sp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_shp'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_shp'

/-- info: 'SvelteReactivity.Pkg07Reactivity13.cut_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.cut_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.detach_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.detach_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.emit_up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.emit_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markDead_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markDead_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Good.ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Good.ok

/-- info: 'SvelteReactivity.Pkg07Reactivity13.fuel_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.fuel_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity13.fuel_exc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.fuel_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity13.kill_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.kill_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.shp_ex' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.shp_ex

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Cov.unmark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Cov.unmark

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Cov.sameQ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Cov.sameQ

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Tree.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Tree.of

/-- info: 'SvelteReactivity.Pkg07Reactivity13.ki_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.ki_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Bat.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Bat.of

/-- info: 'SvelteReactivity.Pkg07Reactivity13.arOk_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.arOk_mem

/-- info: 'SvelteReactivity.Pkg07Reactivity13.startRun_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.startRun_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.isDirty_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.isDirty_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.commit_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.commit_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.pop_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.pop_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.scheduleE_stk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.scheduleE_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity13.selfInv_stk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.selfInv_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity13.scheduleE_upv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.scheduleE_upv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.selfInv_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.selfInv_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.commit_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.commit_post

/-- info: 'SvelteReactivity.Pkg07Reactivity13.create_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.create_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.attach_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.attach_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.climbs_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.climbs_mono

/-- info: 'SvelteReactivity.Pkg07Reactivity13.climbs_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.climbs_below

/-- info: 'SvelteReactivity.Pkg07Reactivity13.climbs_root' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.climbs_root

/-- info: 'SvelteReactivity.Pkg07Reactivity13.region_below' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.region_below

/-- info: 'SvelteReactivity.Pkg07Reactivity13.scheduleE_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.scheduleE_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Open.low' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Open.low

/-- info: 'SvelteReactivity.Pkg07Reactivity13.schedM_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.schedM_up

/-- info: 'SvelteReactivity.Pkg07Reactivity13.schedM_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.schedM_in

/-- info: 'SvelteReactivity.Pkg07Reactivity13.due_or_que' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.due_or_que

/-- info: 'SvelteReactivity.Pkg07Reactivity13.resched_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.resched_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.attachS_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.attachS_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.pause_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.pause_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.resume_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.resume_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Cn.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Cn.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Cn.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Cn.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Ctx.cn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Ctx.cn

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Cn.hf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Cn.hf

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Cov.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Cov.move

/-- info: 'SvelteReactivity.Pkg07Reactivity13.setF_rest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.setF_rest

/-- info: 'SvelteReactivity.Pkg07Reactivity13.clean_rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.clean_rest

/-- info: 'SvelteReactivity.Pkg07Reactivity13.walk_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.walk_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Cov.grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Cov.grow

/-- info: 'SvelteReactivity.Pkg07Reactivity13.openB_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.openB_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Rl.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Rl.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Rl.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Rl.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Rl.back' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Rl.back

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Rl.vl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Rl.vl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Rl.cn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Rl.cn

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Rl.bat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Rl.bat

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Due.root' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Due.root

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Due.lower' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Due.lower

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Cov.cut' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Cov.cut

/-- info: 'SvelteReactivity.Pkg07Reactivity13.climb_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.climb_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.nsB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.nsB_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity13.NS.nc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.NS.nc

/-- info: 'SvelteReactivity.Pkg07Reactivity13.resolveL_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.resolveL_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.recollect_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.recollect_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.commitB_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.commitB_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.popE_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.popE_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.tail_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.tail_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Ctx.weak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Ctx.weak

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Ctx.drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Ctx.drop

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Fx.head' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Fx.head

/-- info: 'SvelteReactivity.Pkg07Reactivity13.act_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.act_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.exec_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.exec_pre

/-- info: 'SvelteReactivity.Pkg07Reactivity13.abrupt_exc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.abrupt_exc

/-- info: 'SvelteReactivity.Pkg07Reactivity13.nfl_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.nfl_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.fend_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.fend_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.fresh_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.fresh_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.collect_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.collect_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.spawn_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.spawn_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.runE_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.runE_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.eff_open' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.eff_open

/-- info: 'SvelteReactivity.Pkg07Reactivity13.ne_br_root' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.ne_br_root

/-- info: 'SvelteReactivity.Pkg07Reactivity13.nc_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.nc_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity13.pass_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.pass_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.enter_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.enter_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.evals_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.evals_pre

/-- info: 'SvelteReactivity.Pkg07Reactivity13.go_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.go_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Src.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Src.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Ks.acc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Ks.acc

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Step.src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Step.src

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Vs.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Vs.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.vself' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.vself

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Src.vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Src.vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.vs_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.vs_refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.vs_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.vs_d

/-- info: 'SvelteReactivity.Pkg07Reactivity13.step_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.step_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markAll_dk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markAll_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity13.ensure_dk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.ensure_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity13.change_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.change_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.ens_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.ens_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.wr_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.wr_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.ar_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.ar_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.wrF_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.wrF_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.wrL_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.wrL_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.asg_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.asg_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.rd_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.rd_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_ks' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_ks

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upF_dk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upF_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity13.isDirty_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.isDirty_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.emit_src' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.emit_src

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_src

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upE_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upE_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.tear_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.tear_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.startRun_src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.startRun_src

/-- info: 'SvelteReactivity.Pkg07Reactivity13.popRun_src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.popRun_src

/-- info: 'SvelteReactivity.Pkg07Reactivity13.weaken_dk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.weaken_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity13.scheduleE_src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.scheduleE_src

/-- info: 'SvelteReactivity.Pkg07Reactivity13.selfInv_src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.selfInv_src

/-- info: 'SvelteReactivity.Pkg07Reactivity13.commit_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.commit_mem

/-- info: 'SvelteReactivity.Pkg07Reactivity13.commit_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.commit_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.raise_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.raise_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.abrupt_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.abrupt_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.create_src' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.create_src

/-- info: 'SvelteReactivity.Pkg07Reactivity13.attach_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.attach_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.map_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.map_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.foldl_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.foldl_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.resched_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.resched_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.fresh_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.fresh_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.attachS_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.attachS_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markDead_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markDead_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.pauseE_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.pauseE_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.schedM_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.schedM_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.resumeE_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.resumeE_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.climb_dk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.climb_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity13.resolveL_dk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.resolveL_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity13.openB_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.openB_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.recollect_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.recollect_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.commitB_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.commitB_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.q_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.q_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.clean_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.clean_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upF_vs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upF_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.go_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.go_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.unmark_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.unmark_some

/-- info: 'SvelteReactivity.Pkg07Reactivity13.step_vs'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.step_vs'

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Below.fwd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Below.fwd

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Ih.keep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Ih.keep

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Tree.cl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Tree.cl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Below.back' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Below.back

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Lf.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Lf.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Lf.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Lf.same

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Lf.shp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Lf.shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Lf.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Lf.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Lf.upE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Lf.upE

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Lf.absorb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Lf.absorb

/-- info: 'SvelteReactivity.Pkg07Reactivity13.foldl_shp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.foldl_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.clean_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.clean_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.ensure_shp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.ensure_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.upF_shp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.upF_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markOne_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markOne_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.addW_shp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.addW_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.weaken_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.weaken_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.wr_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.wr_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.wrL_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.wrL_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.selfInv_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.selfInv_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.commit_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.commit_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.startRun_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.startRun_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.isDirty_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.isDirty_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.tear_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.tear_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.schedM_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.schedM_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.resched_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.resched_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.openB_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.openB_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.recollect_shp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.recollect_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.commitB_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.commitB_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.climb_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.climb_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.resolveL_shp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.resolveL_shp

/-- info: 'SvelteReactivity.Pkg07Reactivity13.attach_lf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.attach_lf

/-- info: 'SvelteReactivity.Pkg07Reactivity13.attachS_lf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.attachS_lf

/-- info: 'SvelteReactivity.Pkg07Reactivity13.create_lf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.create_lf

/-- info: 'SvelteReactivity.Pkg07Reactivity13.pause_lf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.pause_lf

/-- info: 'SvelteReactivity.Pkg07Reactivity13.resume_lf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.resume_lf

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markDead_aux' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markDead_aux

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markDead_lf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markDead_lf

/-- info: 'SvelteReactivity.Pkg07Reactivity13.kill_lf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.kill_lf

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Lf.none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Lf.none

/-- info: 'SvelteReactivity.Pkg07Reactivity13.go_lf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.go_lf

/-- info: 'SvelteReactivity.Pkg07Reactivity13.stopOf_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.stopOf_none

/-- info: 'SvelteReactivity.Pkg07Reactivity13.lastReads_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.lastReads_app

/-- info: 'SvelteReactivity.Pkg07Reactivity13.lastReads_stop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.lastReads_stop

/-- info: 'SvelteReactivity.Pkg07Reactivity13.no_stop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.no_stop

/-- info: 'SvelteReactivity.Pkg07Reactivity13.K.nod' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.K.nod

/-- info: 'SvelteReactivity.Pkg07Reactivity13.K.je' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.K.je

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Step.jq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Step.jq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.K.jq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.K.jq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.weaken_qt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.weaken_qt

/-- info: 'SvelteReactivity.Pkg07Reactivity13.popRun_jq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.popRun_jq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.commit_jq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.commit_jq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.abrupt_jq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.abrupt_jq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.tear_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.tear_left

/-- info: 'SvelteReactivity.Pkg07Reactivity13.tear_jq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.tear_jq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.startRun_jq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.startRun_jq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.create_jq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.create_jq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.markDead_jq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.markDead_jq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.go_jq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.go_jq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.opGo_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.opGo_good

/-- info: 'SvelteReactivity.Pkg07Reactivity13.leave_status' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.leave_status

/-- info: 'SvelteReactivity.Pkg07Reactivity13.unmark_rec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.unmark_rec

/-- info: 'SvelteReactivity.Pkg07Reactivity13.settle_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.settle_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.no_marks_after_exception' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.no_marks_after_exception

/-- info: 'SvelteReactivity.Pkg07Reactivity13.reach_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.reach_wf

/-- info: 'SvelteReactivity.Pkg07Reactivity13.stkE_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.stkE_nil

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Fo.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Fo.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Fo.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Fo.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.step_fate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.step_fate

/-- info: 'SvelteReactivity.Pkg07Reactivity13.runs_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.runs_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity13.runs_fate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.runs_fate

/-- info: 'SvelteReactivity.Pkg07Reactivity13.root_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.root_kept

/-- info: 'SvelteReactivity.Pkg07Reactivity13.root_destroyed_only_if_asked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.root_destroyed_only_if_asked

/-- info: 'SvelteReactivity.Pkg07Reactivity13.init_qs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.init_qs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.opGo_qs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.opGo_qs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.step_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.step_calm

/-- info: 'SvelteReactivity.Pkg07Reactivity13.step_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.step_lost

/-- info: 'SvelteReactivity.Pkg07Reactivity13.settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.settled

/-- info: 'SvelteReactivity.Pkg07Reactivity13.step_qs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.step_qs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.reach_qs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.reach_qs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.lost_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.lost_back

/-- info: 'SvelteReactivity.Pkg07Reactivity13.runs_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.runs_lost

/-- info: 'SvelteReactivity.Pkg07Reactivity13.runs_lf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.runs_lf

/-- info: 'SvelteReactivity.Pkg07Reactivity13.below_linear' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.below_linear

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Below.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Below.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity13.below_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.below_le

/-- info: 'SvelteReactivity.Pkg07Reactivity13.stays_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.stays_open

/-- info: 'SvelteReactivity.Pkg07Reactivity13.flush_settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.flush_settles

/-- info: 'SvelteReactivity.Pkg07Reactivity13.reach_vi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.reach_vi

/-- info: 'SvelteReactivity.Pkg07Reactivity13.runs_vs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.runs_vs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.keeps_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.keeps_running

/-- info: 'SvelteReactivity.Pkg07Reactivity13.root_effects_keep_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.root_effects_keep_running

/-- info: 'SvelteReactivity.Pkg07Reactivity13.reach_ih' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.reach_ih

/-- info: 'SvelteReactivity.Pkg07Reactivity13.open_of_unpaused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.open_of_unpaused

/-- info: 'SvelteReactivity.Pkg07Reactivity13.root_effects_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.root_effects_settle

/-- info: 'SvelteReactivity.Pkg07Reactivity13.write_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.write_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity13.reach_jq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.reach_jq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.no_dependencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.no_dependencies

/-- info: 'SvelteReactivity.Pkg07Reactivity13.reads_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.reads_nothing

/-- info: 'SvelteReactivity.Pkg07Reactivity13.no_dependencies_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.no_dependencies_now

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.acyclic

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.st_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.st_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.has_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.has_some

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.ev_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.ev_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.root3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.root3

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.user4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.user4

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.rt3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.rt3

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.below4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.below4

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.open4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.open4

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.between' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.between

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.st2_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.st2_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.first2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.first2

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.user2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.user2

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.st3_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.st3_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.root3'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.root3'

/-- info: 'SvelteReactivity.Pkg07Reactivity13.Examples.user4'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity13.Examples.user4'
