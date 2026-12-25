/-
  Annex D.6 (SvelteRender), work package 13-transitions-05: axiom audit of the log of transition runs, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is
  listed, in file order.
-/
import SvelteRender.Pkg13Transitions05
import SvelteRender.Pkg13Transitions05Runs
import SvelteRender.Pkg13Transitions05Inv
import SvelteRender.Pkg13Transitions05Ops
import SvelteRender.Pkg13Transitions05Tree
import SvelteRender.Pkg13Transitions05Reach
import SvelteRender.Pkg13Transitions05Reqs
import SvelteRender.Pkg13Transitions05Command
import SvelteRender.Pkg13Transitions05Examples

/-- info: 'SvelteRender.Pkg13Transitions05.Idn.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Idn.refl

/-- info: 'SvelteRender.Pkg13Transitions05.Idn.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Idn.trans

/-- info: 'SvelteRender.Pkg13Transitions05.Q.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Q.of_eq

/-- info: 'SvelteRender.Pkg13Transitions05.Q.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Q.refl

/-- info: 'SvelteRender.Pkg13Transitions05.Q.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Q.trans

/-- info: 'SvelteRender.Pkg13Transitions05.Q.weak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Q.weak

/-- info: 'SvelteRender.Pkg13Transitions05.Q.fwd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Q.fwd

/-- info: 'SvelteRender.Pkg13Transitions05.q_setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_setRun

/-- info: 'SvelteRender.Pkg13Transitions05.q_setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_setMgr

/-- info: 'SvelteRender.Pkg13Transitions05.q_abortRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_abortRun

/-- info: 'SvelteRender.Pkg13Transitions05.q_deactCp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_deactCp

/-- info: 'SvelteRender.Pkg13Transitions05.deactCp_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.deactCp_get

/-- info: 'SvelteRender.Pkg13Transitions05.q_abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_abortOpt

/-- info: 'SvelteRender.Pkg13Transitions05.q_addLog' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_addLog

/-- info: 'SvelteRender.Pkg13Transitions05.q_decr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_decr

/-- info: 'SvelteRender.Pkg13Transitions05.q_stopAnim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_stopAnim

/-- info: 'SvelteRender.Pkg13Transitions05.abortRun_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.abortRun_get

/-- info: 'SvelteRender.Pkg13Transitions05.q_getConfig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_getConfig

/-- info: 'SvelteRender.Pkg13Transitions05.q_finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_finishRun

/-- info: 'SvelteRender.Pkg13Transitions05.q_startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_startRun

/-- info: 'SvelteRender.Pkg13Transitions05.q_stopFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_stopFold

/-- info: 'SvelteRender.Pkg13Transitions05.q_destroyEl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_destroyEl

/-- info: 'SvelteRender.Pkg13Transitions05.q_destroyL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_destroyL

/-- info: 'SvelteRender.Pkg13Transitions05.q_destroyU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_destroyU

/-- info: 'SvelteRender.Pkg13Transitions05.q_sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_sweepL

/-- info: 'SvelteRender.Pkg13Transitions05.q_sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_sweepU

/-- info: 'SvelteRender.Pkg13Transitions05.q_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_sweep

/-- info: 'SvelteRender.Pkg13Transitions05.q_failCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_failCheck

/-- info: 'SvelteRender.Pkg13Transitions05.q_instL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.q_instL

/-- info: 'SvelteRender.Pkg13Transitions05.ents_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.ents_append

/-- info: 'SvelteRender.Pkg13Transitions05.mem_ents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.mem_ents

/-- info: 'SvelteRender.Pkg13Transitions05.add_log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.add_log

/-- info: 'SvelteRender.Pkg13Transitions05.subL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.subL_append

/-- info: 'SvelteRender.Pkg13Transitions05.subL_ents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.subL_ents

/-- info: 'SvelteRender.Pkg13Transitions05.subL_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.subL_other

/-- info: 'SvelteRender.Pkg13Transitions05.Froz.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Froz.refl

/-- info: 'SvelteRender.Pkg13Transitions05.Shape.req' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Shape.req

/-- info: 'SvelteRender.Pkg13Transitions05.Shape.req_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Shape.req_unique

/-- info: 'SvelteRender.Pkg13Transitions05.T1.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.T1.mono

/-- info: 'SvelteRender.Pkg13Transitions05.Begun.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Begun.mono

/-- info: 'SvelteRender.Pkg13Transitions05.Body.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Body.mono

/-- info: 'SvelteRender.Pkg13Transitions05.Shape.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Shape.mono

/-- info: 'SvelteRender.Pkg13Transitions05.Ext.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Ext.refl

/-- info: 'SvelteRender.Pkg13Transitions05.Ext.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Ext.trans

/-- info: 'SvelteRender.Pkg13Transitions05.ReqDef.app' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.ReqDef.app

/-- info: 'SvelteRender.Pkg13Transitions05.Q.froz' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Q.froz

/-- info: 'SvelteRender.Pkg13Transitions05.I.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.I.step

/-- info: 'SvelteRender.Pkg13Transitions05.Ext.of_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Ext.of_q

/-- info: 'SvelteRender.Pkg13Transitions05.I.quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.I.quiet

/-- info: 'SvelteRender.Pkg13Transitions05.I.tasks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.I.tasks

/-- info: 'SvelteRender.Pkg13Transitions05.I.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.I.same

/-- info: 'SvelteRender.Pkg13Transitions05.Ext.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Ext.same

/-- info: 'SvelteRender.Pkg13Transitions05.Ext.of_mgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Ext.of_mgr

/-- info: 'SvelteRender.Pkg13Transitions05.I.clock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.I.clock

/-- info: 'SvelteRender.Pkg13Transitions05.Shape.waiting' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Shape.waiting

/-- info: 'SvelteRender.Pkg13Transitions05.ents_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.ents_one

/-- info: 'SvelteRender.Pkg13Transitions05.finActs_fin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.finActs_fin

/-- info: 'SvelteRender.Pkg13Transitions05.finActs_frame' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.finActs_frame

/-- info: 'SvelteRender.Pkg13Transitions05.keyActs_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.keyActs_plain

/-- info: 'SvelteRender.Pkg13Transitions05.stillActs_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.stillActs_plain

/-- info: 'SvelteRender.Pkg13Transitions05.initActs_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.initActs_plain

/-- info: 'SvelteRender.Pkg13Transitions05.immediate_dur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.immediate_dur

/-- info: 'SvelteRender.Pkg13Transitions05.startRun_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.startRun_ok

/-- info: 'SvelteRender.Pkg13Transitions05.finishRun_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.finishRun_ok

/-- info: 'SvelteRender.Pkg13Transitions05.pushRun_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.pushRun_ok

/-- info: 'SvelteRender.Pkg13Transitions05.launch_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.launch_ok

/-- info: 'SvelteRender.Pkg13Transitions05.runTransition_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.runTransition_ok

/-- info: 'SvelteRender.Pkg13Transitions05.doTask_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.doTask_ok

/-- info: 'SvelteRender.Pkg13Transitions05.doTasks_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.doTasks_ok

/-- info: 'SvelteRender.Pkg13Transitions05.drain1_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.drain1_ok

/-- info: 'SvelteRender.Pkg13Transitions05.startRun_tasks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.startRun_tasks

/-- info: 'SvelteRender.Pkg13Transitions05.drain_tasks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.drain_tasks

/-- info: 'SvelteRender.Pkg13Transitions05.drain_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.drain_ok

/-- info: 'SvelteRender.Pkg13Transitions05.Ok.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Ok.refl

/-- info: 'SvelteRender.Pkg13Transitions05.Ok.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Ok.trans

/-- info: 'SvelteRender.Pkg13Transitions05.Ok.u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Ok.u

/-- info: 'SvelteRender.Pkg13Transitions05.resetRun_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.resetRun_ok

/-- info: 'SvelteRender.Pkg13Transitions05.I.setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.I.setMgr

/-- info: 'SvelteRender.Pkg13Transitions05.runMgr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.runMgr_ok

/-- info: 'SvelteRender.Pkg13Transitions05.transitionIn_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.transitionIn_ok

/-- info: 'SvelteRender.Pkg13Transitions05.transitionOut_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.transitionOut_ok

/-- info: 'SvelteRender.Pkg13Transitions05.applyAnimation_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.applyAnimation_ok

/-- info: 'SvelteRender.Pkg13Transitions05.foldl_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.foldl_ok

/-- info: 'SvelteRender.Pkg13Transitions05.create_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.create_ok

/-- info: 'SvelteRender.Pkg13Transitions05.pauseUnit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.pauseUnit_ok

/-- info: 'SvelteRender.Pkg13Transitions05.resumeUnit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.resumeUnit_ok

/-- info: 'SvelteRender.Pkg13Transitions05.mapU_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.mapU_ok

/-- info: 'SvelteRender.Pkg13Transitions05.addU_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.addU_ok

/-- info: 'SvelteRender.Pkg13Transitions05.blockUpd_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.blockUpd_ok

/-- info: 'SvelteRender.Pkg13Transitions05.animateItems_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.animateItems_ok

/-- info: 'SvelteRender.Pkg13Transitions05.updL_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.updL_ok

/-- info: 'SvelteRender.Pkg13Transitions05.runEffs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.runEffs_ok

/-- info: 'SvelteRender.Pkg13Transitions05.stepAt_u' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.stepAt_u

/-- info: 'SvelteRender.Pkg13Transitions05.settle_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.settle_u

/-- info: 'SvelteRender.Pkg13Transitions05.settle_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.settle_done

/-- info: 'SvelteRender.Pkg13Transitions05.settle_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.settle_ok

/-- info: 'SvelteRender.Pkg13Transitions05.stepAt_tasks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.stepAt_tasks

/-- info: 'SvelteRender.Pkg13Transitions05.settle_tasks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.settle_tasks

/-- info: 'SvelteRender.Pkg13Transitions05.settle_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.settle_now

/-- info: 'SvelteRender.Pkg13Transitions05.finish_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.finish_ok

/-- info: 'SvelteRender.Pkg13Transitions05.tickRun_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.tickRun_eq

/-- info: 'SvelteRender.Pkg13Transitions05.ticks_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.ticks_ok

/-- info: 'SvelteRender.Pkg13Transitions05.subL_ticks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.subL_ticks

/-- info: 'SvelteRender.Pkg13Transitions05.init_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.init_ok

/-- info: 'SvelteRender.Pkg13Transitions05.frame_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.frame_eq

/-- info: 'SvelteRender.Pkg13Transitions05.frame_tasks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.frame_tasks

/-- info: 'SvelteRender.Pkg13Transitions05.flush_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.flush_ok

/-- info: 'SvelteRender.Pkg13Transitions05.reach_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.reach_ok

/-- info: 'SvelteRender.Pkg13Transitions05.mem_initActs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.mem_initActs

/-- info: 'SvelteRender.Pkg13Transitions05.mem_keyActs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.mem_keyActs

/-- info: 'SvelteRender.Pkg13Transitions05.mem_stillActs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.mem_stillActs

/-- info: 'SvelteRender.Pkg13Transitions05.mem_finActs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.mem_finActs

/-- info: 'SvelteRender.Pkg13Transitions05.Shape.life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Shape.life

/-- info: 'SvelteRender.Pkg13Transitions05.reach_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.reach_life

/-- info: 'SvelteRender.Pkg13Transitions05.mem_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.mem_sub

/-- info: 'SvelteRender.Pkg13Transitions05.run_of_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.run_of_entry

/-- info: 'SvelteRender.Pkg13Transitions05.sub_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.sub_split

/-- info: 'SvelteRender.Pkg13Transitions05.ini_acts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.ini_acts

/-- info: 'SvelteRender.Pkg13Transitions05.K_acts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.K_acts

/-- info: 'SvelteRender.Pkg13Transitions05.E_acts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.E_acts

/-- info: 'SvelteRender.Pkg13Transitions05.run_delay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.run_delay

/-- info: 'SvelteRender.Pkg13Transitions05.run_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.run_starts

/-- info: 'SvelteRender.Pkg13Transitions05.run_u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.run_u

/-- info: 'SvelteRender.Pkg13Transitions05.split_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.split_mem

/-- info: 'SvelteRender.Pkg13Transitions05.split_uniq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.split_uniq

/-- info: 'SvelteRender.Pkg13Transitions05.split_prefix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.split_prefix

/-- info: 'SvelteRender.Pkg13Transitions05.easing_default' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.easing_default

/-- info: 'SvelteRender.Pkg13Transitions05.filterMap_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.filterMap_none

/-- info: 'SvelteRender.Pkg13Transitions05.not_begun_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.not_begun_before

/-- info: 'SvelteRender.Pkg13Transitions05.run_easing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.run_easing

/-- info: 'SvelteRender.Pkg13Transitions05.run_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.run_ends

/-- info: 'SvelteRender.Pkg13Transitions05.events_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.events_order

/-- info: 'SvelteRender.Pkg13Transitions05.run_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.run_zero

/-- info: 'SvelteRender.Pkg13Transitions05.run_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.run_final

/-- info: 'SvelteRender.Pkg13Transitions05.request_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.request_zero

/-- info: 'SvelteRender.Pkg13Transitions05.frame_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.frame_run

/-- info: 'SvelteRender.Pkg13Transitions05.play_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.play_start

/-- info: 'SvelteRender.Pkg13Transitions05.run_tick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.run_tick

/-- info: 'SvelteRender.Pkg13Transitions05.run_tick_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.run_tick_end

/-- info: 'SvelteRender.Pkg13Transitions05.later_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.later_run

/-- info: 'SvelteRender.Pkg13Transitions05.finish_isFin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.finish_isFin

/-- info: 'SvelteRender.Pkg13Transitions05.deactivated_no_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.deactivated_no_end

/-- info: 'SvelteRender.Pkg13Transitions05.reversed_no_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.reversed_no_end

/-- info: 'SvelteRender.Pkg13Transitions05.reversed_no_end_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.reversed_no_end_plain

/-- info: 'SvelteRender.Pkg13Transitions05.runTransition_cp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.runTransition_cp

/-- info: 'SvelteRender.Pkg13Transitions05.reversal_counterpart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.reversal_counterpart

/-- info: 'SvelteRender.Pkg13Transitions05.instL_kid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.instL_kid

/-- info: 'SvelteRender.Pkg13Transitions05.instL_prog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.instL_prog

/-- info: 'SvelteRender.Pkg13Transitions05.mount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.mount_eq

/-- info: 'SvelteRender.Pkg13Transitions05.updL_kid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.updL_kid

/-- info: 'SvelteRender.Pkg13Transitions05.updL_prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.updL_prog

/-- info: 'SvelteRender.Pkg13Transitions05.flush_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.flush_eq

/-- info: 'SvelteRender.Pkg13Transitions05.Reach.mount1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Reach.mount1

/-- info: 'SvelteRender.Pkg13Transitions05.Reach.flush1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.Reach.flush1

/-- info: 'SvelteRender.Pkg13Transitions05.r0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.r0

/-- info: 'SvelteRender.Pkg13Transitions05.r1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.r1

/-- info: 'SvelteRender.Pkg13Transitions05.r2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.r2

/-- info: 'SvelteRender.Pkg13Transitions05.r3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.r3

/-- info: 'SvelteRender.Pkg13Transitions05.r4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.r4

/-- info: 'SvelteRender.Pkg13Transitions05.r5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.r5

/-- info: 'SvelteRender.Pkg13Transitions05.r6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.r6

/-- info: 'SvelteRender.Pkg13Transitions05.of_look' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.of_look

/-- info: 'SvelteRender.Pkg13Transitions05.split_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.split_any

/-- info: 'SvelteRender.Pkg13Transitions05.rz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions05.rz
