/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: axiom audit of the calls of transition functions,
  in the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends
  on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the modules is listed, in file order.
-/
import SvelteRender.Pkg13Transitions03
import SvelteRender.Pkg13Transitions03Command
import SvelteRender.Pkg13Transitions03Runs
import SvelteRender.Pkg13Transitions03Hist
import SvelteRender.Pkg13Transitions03Eval
import SvelteRender.Pkg13Transitions03Inv
import SvelteRender.Pkg13Transitions03Ops
import SvelteRender.Pkg13Transitions03Start
import SvelteRender.Pkg13Transitions03Trans
import SvelteRender.Pkg13Transitions03Drain
import SvelteRender.Pkg13Transitions03Tree
import SvelteRender.Pkg13Transitions03Create
import SvelteRender.Pkg13Transitions03Sweep
import SvelteRender.Pkg13Transitions03Reach
import SvelteRender.Pkg13Transitions03Reqs
import SvelteRender.Pkg13Transitions03Examples

/-- info: 'SvelteRender.Pkg13Transitions03.MKeep.rfl'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.MKeep.rfl'

/-- info: 'SvelteRender.Pkg13Transitions03.RKeep.rfl'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.RKeep.rfl'

/-- info: 'SvelteRender.Pkg13Transitions03.RKeep.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.RKeep.trans

/-- info: 'SvelteRender.Pkg13Transitions03.MKeep.none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.MKeep.none

/-- info: 'SvelteRender.Pkg13Transitions03.PS.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.PS.of_eq

/-- info: 'SvelteRender.Pkg13Transitions03.PS.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.PS.refl

/-- info: 'SvelteRender.Pkg13Transitions03.PS.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.PS.trans

/-- info: 'SvelteRender.Pkg13Transitions03.PS.trans'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.PS.trans'

/-- info: 'SvelteRender.Pkg13Transitions03.ps_setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ps_setRun

/-- info: 'SvelteRender.Pkg13Transitions03.ps_setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ps_setMgr

/-- info: 'SvelteRender.Pkg13Transitions03.ps_endMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ps_endMgr

/-- info: 'SvelteRender.Pkg13Transitions03.ps_addLog' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ps_addLog

/-- info: 'SvelteRender.Pkg13Transitions03.ps_abortRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ps_abortRun

/-- info: 'SvelteRender.Pkg13Transitions03.ps_abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ps_abortOpt

/-- info: 'SvelteRender.Pkg13Transitions03.ps_decr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ps_decr

/-- info: 'SvelteRender.Pkg13Transitions03.setRun_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.setRun_self

/-- info: 'SvelteRender.Pkg13Transitions03.Oth.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Oth.of_eq

/-- info: 'SvelteRender.Pkg13Transitions03.Oth.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Oth.trans

/-- info: 'SvelteRender.Pkg13Transitions03.Oth.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Oth.setRun

/-- info: 'SvelteRender.Pkg13Transitions03.Oth.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Oth.abortOpt

/-- info: 'SvelteRender.Pkg13Transitions03.Oth.decr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Oth.decr

/-- info: 'SvelteRender.Pkg13Transitions03.ps_finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ps_finishRun

/-- info: 'SvelteRender.Pkg13Transitions03.oth_finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.oth_finishRun

/-- info: 'SvelteRender.Pkg13Transitions03.oth_startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.oth_startRun

/-- info: 'SvelteRender.Pkg13Transitions03.ps_startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ps_startRun

/-- info: 'SvelteRender.Pkg13Transitions03.denPW_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.denPW_congr

/-- info: 'SvelteRender.Pkg13Transitions03.ReadBefore.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ReadBefore.cons

/-- info: 'SvelteRender.Pkg13Transitions03.lastLoc_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.lastLoc_read

/-- info: 'SvelteRender.Pkg13Transitions03.Valid.split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Valid.split

/-- info: 'SvelteRender.Pkg13Transitions03.Valid.next' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Valid.next

/-- info: 'SvelteRender.Pkg13Transitions03.seg_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.seg_sub

/-- info: 'SvelteRender.Pkg13Transitions03.seg_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.seg_append

/-- info: 'SvelteRender.Pkg13Transitions03.prog_below' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.prog_below

/-- info: 'SvelteRender.Pkg13Transitions03.graph_acyclic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.graph_acyclic

/-- info: 'SvelteRender.Pkg13Transitions03.trueVal_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.trueVal_congr

/-- info: 'SvelteRender.Pkg13Transitions03.readSig_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.readSig_ok

/-- info: 'SvelteRender.Pkg13Transitions03.evalD_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.evalD_ok

/-- info: 'SvelteRender.Pkg13Transitions03.evalP_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.evalP_ok

/-- info: 'SvelteRender.Pkg13Transitions03.PS.mgr_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.PS.mgr_of

/-- info: 'SvelteRender.Pkg13Transitions03.PS.run_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.PS.run_of

/-- info: 'SvelteRender.Pkg13Transitions03.Res.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Res.keep

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.ps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.ps

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.endIntro' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.endIntro

/-- info: 'SvelteRender.Pkg13Transitions03.Same.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Same.refl

/-- info: 'SvelteRender.Pkg13Transitions03.Same.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Same.trans

/-- info: 'SvelteRender.Pkg13Transitions03.PS.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.PS.same

/-- info: 'SvelteRender.Pkg13Transitions03.cfgOf_call' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.cfgOf_call

/-- info: 'SvelteRender.Pkg13Transitions03.ndef_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ndef_zero

/-- info: 'SvelteRender.Pkg13Transitions03.ndef_call' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ndef_call

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.call

/-- info: 'SvelteRender.Pkg13Transitions03.obtain_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.obtain_ok

/-- info: 'SvelteRender.Pkg13Transitions03.Qt.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Qt.refl

/-- info: 'SvelteRender.Pkg13Transitions03.Qt.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Qt.trans

/-- info: 'SvelteRender.Pkg13Transitions03.PS.qt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.PS.qt

/-- info: 'SvelteRender.Pkg13Transitions03.Ready.introEnd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Ready.introEnd

/-- info: 'SvelteRender.Pkg13Transitions03.endEv_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.endEv_eq

/-- info: 'SvelteRender.Pkg13Transitions03.not_any_fin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.not_any_fin

/-- info: 'SvelteRender.Pkg13Transitions03.endOf_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.endOf_some

/-- info: 'SvelteRender.Pkg13Transitions03.startRun_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.startRun_ok

/-- info: 'SvelteRender.Pkg13Transitions03.finishRun_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.finishRun_ok

/-- info: 'SvelteRender.Pkg13Transitions03.setRun_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.setRun_get

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.setCfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.setCfg

/-- info: 'SvelteRender.Pkg13Transitions03.begin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.begin2

/-- info: 'SvelteRender.Pkg13Transitions03.begin_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.begin_ok

/-- info: 'SvelteRender.Pkg13Transitions03.Fr.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Fr.refl

/-- info: 'SvelteRender.Pkg13Transitions03.Fr.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Fr.mono

/-- info: 'SvelteRender.Pkg13Transitions03.Fr.trans'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Fr.trans'

/-- info: 'SvelteRender.Pkg13Transitions03.Fr.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Fr.trans

/-- info: 'SvelteRender.Pkg13Transitions03.lastRun_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.lastRun_append

/-- info: 'SvelteRender.Pkg13Transitions03.Fr.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Fr.of

/-- info: 'SvelteRender.Pkg13Transitions03.Qt.fr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Qt.fr

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.setRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.setRuns

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.request' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.request

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.failE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.failE

/-- info: 'SvelteRender.Pkg13Transitions03.pushRun_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.pushRun_get

/-- info: 'SvelteRender.Pkg13Transitions03.pushRun_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.pushRun_new

/-- info: 'SvelteRender.Pkg13Transitions03.pushRun_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.pushRun_len

/-- info: 'SvelteRender.Pkg13Transitions03.pushRun_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.pushRun_keep

/-- info: 'SvelteRender.Pkg13Transitions03.pushRun_u' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.pushRun_u

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.push

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.defer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.defer

/-- info: 'SvelteRender.Pkg13Transitions03.runTransition_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.runTransition_ok

/-- info: 'SvelteRender.Pkg13Transitions03.abort_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.abort_ok

/-- info: 'SvelteRender.Pkg13Transitions03.mapsRefl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.mapsRefl

/-- info: 'SvelteRender.Pkg13Transitions03.Ready.request' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Ready.request

/-- info: 'SvelteRender.Pkg13Transitions03.ni_request' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ni_request

/-- info: 'SvelteRender.Pkg13Transitions03.trans_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.trans_tail

/-- info: 'SvelteRender.Pkg13Transitions03.TOk.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.TOk.mono

/-- info: 'SvelteRender.Pkg13Transitions03.transitionIn_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.transitionIn_ok

/-- info: 'SvelteRender.Pkg13Transitions03.transitionOut_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.transitionOut_ok

/-- info: 'SvelteRender.Pkg13Transitions03.Drn.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Drn.append

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.skip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.skip

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.cast' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.cast

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.silent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.silent

/-- info: 'SvelteRender.Pkg13Transitions03.Valid.run_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Valid.run_unique

/-- info: 'SvelteRender.Pkg13Transitions03.Valid.call_request' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Valid.call_request

/-- info: 'SvelteRender.Pkg13Transitions03.Valid.run_call' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Valid.run_call

/-- info: 'SvelteRender.Pkg13Transitions03.Lq.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Lq.refl

/-- info: 'SvelteRender.Pkg13Transitions03.Lq.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Lq.trans

/-- info: 'SvelteRender.Pkg13Transitions03.Qt.lq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Qt.lq

/-- info: 'SvelteRender.Pkg13Transitions03.Lq.fr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Lq.fr

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.task' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.task

/-- info: 'SvelteRender.Pkg13Transitions03.doTask_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.doTask_ok

/-- info: 'SvelteRender.Pkg13Transitions03.drain_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.drain_ok

/-- info: 'SvelteRender.Pkg13Transitions03.mansI_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.mansI_append

/-- info: 'SvelteRender.Pkg13Transitions03.mem_mansI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.mem_mansI

/-- info: 'SvelteRender.Pkg13Transitions03.node_itsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.node_itsL

/-- info: 'SvelteRender.Pkg13Transitions03.node_itsU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.node_itsU

/-- info: 'SvelteRender.Pkg13Transitions03.mansI_itsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.mansI_itsL

/-- info: 'SvelteRender.Pkg13Transitions03.mansI_itsU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.mansI_itsU

/-- info: 'SvelteRender.Pkg13Transitions03.mansOf_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.mansOf_eq

/-- info: 'SvelteRender.Pkg13Transitions03.els_of_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.els_of_node

/-- info: 'SvelteRender.Pkg13Transitions03.itsU_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.itsU_cons

/-- info: 'SvelteRender.Pkg13Transitions03.itsU_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.itsU_append

/-- info: 'SvelteRender.Pkg13Transitions03.Cl.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Cl.append

/-- info: 'SvelteRender.Pkg13Transitions03.Cl.node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Cl.node

/-- info: 'SvelteRender.Pkg13Transitions03.cl_itsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.cl_itsL

/-- info: 'SvelteRender.Pkg13Transitions03.cl_itsU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.cl_itsU

/-- info: 'SvelteRender.Pkg13Transitions03.tOfL_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.tOfL_sub

/-- info: 'SvelteRender.Pkg13Transitions03.tOfU_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.tOfU_sub

/-- info: 'SvelteRender.Pkg13Transitions03.tOfL_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.tOfL_nodup

/-- info: 'SvelteRender.Pkg13Transitions03.tOfU_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.tOfU_nodup

/-- info: 'SvelteRender.Pkg13Transitions03.tOfL_lv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.tOfL_lv

/-- info: 'SvelteRender.Pkg13Transitions03.tOfU_lv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.tOfU_lv

/-- info: 'SvelteRender.Pkg13Transitions03.tOfL_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.tOfL_congr

/-- info: 'SvelteRender.Pkg13Transitions03.tOfU_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.tOfU_congr

/-- info: 'SvelteRender.Pkg13Transitions03.TI.mgr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.TI.mgr

/-- info: 'SvelteRender.Pkg13Transitions03.TI.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.TI.lt

/-- info: 'SvelteRender.Pkg13Transitions03.TI.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.TI.left

/-- info: 'SvelteRender.Pkg13Transitions03.TI.right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.TI.right

/-- info: 'SvelteRender.Pkg13Transitions03.TI.keep'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.TI.keep'

/-- info: 'SvelteRender.Pkg13Transitions03.TI.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.TI.keep

/-- info: 'SvelteRender.Pkg13Transitions03.Same.bnd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Same.bnd

/-- info: 'SvelteRender.Pkg13Transitions03.Up.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Up.refl

/-- info: 'SvelteRender.Pkg13Transitions03.Pre.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Pre.left

/-- info: 'SvelteRender.Pkg13Transitions03.disj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.disj

/-- info: 'SvelteRender.Pkg13Transitions03.Up.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Up.next

/-- info: 'SvelteRender.Pkg13Transitions03.Up.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Up.seq

/-- info: 'SvelteRender.Pkg13Transitions03.Up.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Up.trans

/-- info: 'SvelteRender.Pkg13Transitions03.Marker.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Marker.mono

/-- info: 'SvelteRender.Pkg13Transitions03.Same.get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Same.get

/-- info: 'SvelteRender.Pkg13Transitions03.transIn_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.transIn_fold

/-- info: 'SvelteRender.Pkg13Transitions03.transOut_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.transOut_fold

/-- info: 'SvelteRender.Pkg13Transitions03.content_mark' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.content_mark

/-- info: 'SvelteRender.Pkg13Transitions03.fr_ps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.fr_ps

/-- info: 'SvelteRender.Pkg13Transitions03.pauseUnit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.pauseUnit_ok

/-- info: 'SvelteRender.Pkg13Transitions03.resumeUnit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.resumeUnit_ok

/-- info: 'SvelteRender.Pkg13Transitions03.mapU_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.mapU_ok

/-- info: 'SvelteRender.Pkg13Transitions03.addU_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.addU_ok

/-- info: 'SvelteRender.Pkg13Transitions03.blockUpd_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.blockUpd_ok

/-- info: 'SvelteRender.Pkg13Transitions03.mem_elsI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.mem_elsI

/-- info: 'SvelteRender.Pkg13Transitions03.New.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.New.nil

/-- info: 'SvelteRender.Pkg13Transitions03.Gn.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Gn.next

/-- info: 'SvelteRender.Pkg13Transitions03.New.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.New.seq

/-- info: 'SvelteRender.Pkg13Transitions03.new_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.new_el

/-- info: 'SvelteRender.Pkg13Transitions03.Bnd.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Bnd.next

/-- info: 'SvelteRender.Pkg13Transitions03.instL_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.instL_new

/-- info: 'SvelteRender.Pkg13Transitions03.create_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.create_ok

/-- info: 'SvelteRender.Pkg13Transitions03.Good.groups' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Good.groups

/-- info: 'SvelteRender.Pkg13Transitions03.itsL_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.itsL_cons

/-- info: 'SvelteRender.Pkg13Transitions03.updL_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.updL_ok

/-- info: 'SvelteRender.Pkg13Transitions03.Dk.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Dk.of_eq

/-- info: 'SvelteRender.Pkg13Transitions03.Dk.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Dk.mono

/-- info: 'SvelteRender.Pkg13Transitions03.Dk.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Dk.trans

/-- info: 'SvelteRender.Pkg13Transitions03.dk_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.dk_abort

/-- info: 'SvelteRender.Pkg13Transitions03.dk_abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.dk_abortOpt

/-- info: 'SvelteRender.Pkg13Transitions03.dk_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.dk_dead

/-- info: 'SvelteRender.Pkg13Transitions03.Own.next' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Own.next

/-- info: 'SvelteRender.Pkg13Transitions03.dk_anim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.dk_anim

/-- info: 'SvelteRender.Pkg13Transitions03.dk_td' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.dk_td

/-- info: 'SvelteRender.Pkg13Transitions03.dk_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.dk_out

/-- info: 'SvelteRender.Pkg13Transitions03.dk_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.dk_el

/-- info: 'SvelteRender.Pkg13Transitions03.Owns.next' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Owns.next

/-- info: 'SvelteRender.Pkg13Transitions03.Owns.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Owns.left

/-- info: 'SvelteRender.Pkg13Transitions03.Owns.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Owns.right

/-- info: 'SvelteRender.Pkg13Transitions03.dk_unlive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.dk_unlive

/-- info: 'SvelteRender.Pkg13Transitions03.dk_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.dk_L

/-- info: 'SvelteRender.Pkg13Transitions03.dk_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.dk_U

/-- info: 'SvelteRender.Pkg13Transitions03.Sw.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Sw.refl

/-- info: 'SvelteRender.Pkg13Transitions03.Sw.seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Sw.seq

/-- info: 'SvelteRender.Pkg13Transitions03.nodup_l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.nodup_l

/-- info: 'SvelteRender.Pkg13Transitions03.nodup_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.nodup_r

/-- info: 'SvelteRender.Pkg13Transitions03.sweepL_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.sweepL_ok

/-- info: 'SvelteRender.Pkg13Transitions03.sweepU_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.sweepU_ok

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.destroy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.destroy

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.upd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.upd

/-- info: 'SvelteRender.Pkg13Transitions03.TI.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.TI.same

/-- info: 'SvelteRender.Pkg13Transitions03.TI.sweep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.TI.sweep

/-- info: 'SvelteRender.Pkg13Transitions03.TI.owns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.TI.owns

/-- info: 'SvelteRender.Pkg13Transitions03.Dk.bnd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Dk.bnd

/-- info: 'SvelteRender.Pkg13Transitions03.sweep_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.sweep_core

/-- info: 'SvelteRender.Pkg13Transitions03.failCheck_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.failCheck_core

/-- info: 'SvelteRender.Pkg13Transitions03.nextDue_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.nextDue_ok

/-- info: 'SvelteRender.Pkg13Transitions03.Qt.core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Qt.core

/-- info: 'SvelteRender.Pkg13Transitions03.settle_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.settle_core

/-- info: 'SvelteRender.Pkg13Transitions03.runEffs_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.runEffs_core

/-- info: 'SvelteRender.Pkg13Transitions03.finish_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.finish_rest

/-- info: 'SvelteRender.Pkg13Transitions03.Inv.write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Inv.write

/-- info: 'SvelteRender.Pkg13Transitions03.writeAll_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.writeAll_core

/-- info: 'SvelteRender.Pkg13Transitions03.Core.silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Core.silent

/-- info: 'SvelteRender.Pkg13Transitions03.Core.upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Core.upd

/-- info: 'SvelteRender.Pkg13Transitions03.Core.good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Core.good

/-- info: 'SvelteRender.Pkg13Transitions03.Built.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Built.of

/-- info: 'SvelteRender.Pkg13Transitions03.flush_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.flush_rest

/-- info: 'SvelteRender.Pkg13Transitions03.frame_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.frame_rest

/-- info: 'SvelteRender.Pkg13Transitions03.init_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.init_core

/-- info: 'SvelteRender.Pkg13Transitions03.mount_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.mount_rest

/-- info: 'SvelteRender.Pkg13Transitions03.reach_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.reach_rest

/-- info: 'SvelteRender.Pkg13Transitions03.reach_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.reach_valid

/-- info: 'SvelteRender.Pkg13Transitions03.var_valOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.var_valOf

/-- info: 'SvelteRender.Pkg13Transitions03.valOf_write' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.valOf_write

/-- info: 'SvelteRender.Pkg13Transitions03.denD_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.denD_der

/-- info: 'SvelteRender.Pkg13Transitions03.request_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.request_next

/-- info: 'SvelteRender.Pkg13Transitions03.request_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.request_calls

/-- info: 'SvelteRender.Pkg13Transitions03.call_requested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.call_requested

/-- info: 'SvelteRender.Pkg13Transitions03.name_lazy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.name_lazy

/-- info: 'SvelteRender.Pkg13Transitions03.name_reassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.name_reassigned

/-- info: 'SvelteRender.Pkg13Transitions03.params_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.params_value

/-- info: 'SvelteRender.Pkg13Transitions03.params_lazy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.params_lazy

/-- info: 'SvelteRender.Pkg13Transitions03.params_lazy_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.params_lazy_root

/-- info: 'SvelteRender.Pkg13Transitions03.dirOf_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.dirOf_iff

/-- info: 'SvelteRender.Pkg13Transitions03.fn_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.fn_arguments

/-- info: 'SvelteRender.Pkg13Transitions03.params_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.params_default

/-- info: 'SvelteRender.Pkg13Transitions03.params_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.params_absent

/-- info: 'SvelteRender.Pkg13Transitions03.fn_timing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.fn_timing

/-- info: 'SvelteRender.Pkg13Transitions03.fn_not_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.fn_not_called

/-- info: 'SvelteRender.Pkg13Transitions03.fn_same_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.fn_same_flush

/-- info: 'SvelteRender.Pkg13Transitions03.mem_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.mem_split

/-- info: 'SvelteRender.Pkg13Transitions03.cfg_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.cfg_kept

/-- info: 'SvelteRender.Pkg13Transitions03.lastRun_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.lastRun_other

/-- info: 'SvelteRender.Pkg13Transitions03.fn_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.fn_reuse

/-- info: 'SvelteRender.Pkg13Transitions03.fn_reuse_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.fn_reuse_all

/-- info: 'SvelteRender.Pkg13Transitions03.finishRun_introEnd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.finishRun_introEnd

/-- info: 'SvelteRender.Pkg13Transitions03.startRun_introEnd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.startRun_introEnd

/-- info: 'SvelteRender.Pkg13Transitions03.fn_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.fn_fresh

/-- info: 'SvelteRender.Pkg13Transitions03.run_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.run_call

/-- info: 'SvelteRender.Pkg13Transitions03.run_plays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.run_plays

/-- info: 'SvelteRender.Pkg13Transitions03.fn_deferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.fn_deferred

/-- info: 'SvelteRender.Pkg13Transitions03.ndef_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ndef_count

/-- info: 'SvelteRender.Pkg13Transitions03.mem_of_ndef' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.mem_of_ndef

/-- info: 'SvelteRender.Pkg13Transitions03.deferred_each_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.deferred_each_run

/-- info: 'SvelteRender.Pkg13Transitions03.deferred_reversed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.deferred_reversed

/-- info: 'SvelteRender.Pkg13Transitions03.ofRaw_default' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ofRaw_default

/-- info: 'SvelteRender.Pkg13Transitions03.ofRaw_given' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.ofRaw_given

/-- info: 'SvelteRender.Pkg13Transitions03.abortOpt_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.abortOpt_run

/-- info: 'SvelteRender.Pkg13Transitions03.finish_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.finish_silent

/-- info: 'SvelteRender.Pkg13Transitions03.start_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.start_default

/-- info: 'SvelteRender.Pkg13Transitions03.default_finishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.default_finishes

/-- info: 'SvelteRender.Pkg13Transitions03.default_finishes_deferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.default_finishes_deferred

/-- info: 'SvelteRender.Pkg13Transitions03.instL_kid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.instL_kid

/-- info: 'SvelteRender.Pkg13Transitions03.instL_prog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.instL_prog

/-- info: 'SvelteRender.Pkg13Transitions03.mount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.mount_eq

/-- info: 'SvelteRender.Pkg13Transitions03.updL_kid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.updL_kid

/-- info: 'SvelteRender.Pkg13Transitions03.updL_prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.updL_prog

/-- info: 'SvelteRender.Pkg13Transitions03.flush_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.flush_eq

/-- info: 'SvelteRender.Pkg13Transitions03.Reach.mount1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Reach.mount1

/-- info: 'SvelteRender.Pkg13Transitions03.Reach.flush1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.Reach.flush1

/-- info: 'SvelteRender.Pkg13Transitions03.r0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.r0

/-- info: 'SvelteRender.Pkg13Transitions03.r1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.r1

/-- info: 'SvelteRender.Pkg13Transitions03.r2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.r2

/-- info: 'SvelteRender.Pkg13Transitions03.r3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.r3

/-- info: 'SvelteRender.Pkg13Transitions03.r4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.r4

/-- info: 'SvelteRender.Pkg13Transitions03.r5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.r5

/-- info: 'SvelteRender.Pkg13Transitions03.rn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions03.rn
