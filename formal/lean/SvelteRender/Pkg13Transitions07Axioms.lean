/-
  Annex D.6 (SvelteRender), work package 13-transitions-07: the axioms of its theorems.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions07Examples

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.back' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.back

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.of_eq

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.refl

/-- info: 'SvelteRender.Pkg13Transitions07.Idn.unab' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Idn.unab

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.trans

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.setRun

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.abort

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.abortOpt

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.deact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.deact

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.setMgr

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.decr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.decr

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.getConfig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.getConfig

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.cps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.cps

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.mi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.mi

/-- info: 'SvelteRender.Pkg13Transitions07.Sp.mo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Sp.mo

/-- info: 'SvelteRender.Pkg13Transitions07.D.step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.step

/-- info: 'SvelteRender.Pkg13Transitions07.D.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.same

/-- info: 'SvelteRender.Pkg13Transitions07.New.of_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.New.of_runs

/-- info: 'SvelteRender.Pkg13Transitions07.D.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.of_eq

/-- info: 'SvelteRender.Pkg13Transitions07.new_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.new_abort

/-- info: 'SvelteRender.Pkg13Transitions07.new_abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.new_abortOpt

/-- info: 'SvelteRender.Pkg13Transitions07.New.split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.New.split

/-- info: 'SvelteRender.Pkg13Transitions07.finish_sp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.finish_sp

/-- info: 'SvelteRender.Pkg13Transitions07.D.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.finish

/-- info: 'SvelteRender.Pkg13Transitions07.start_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.start_eq

/-- info: 'SvelteRender.Pkg13Transitions07.D.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.start

/-- info: 'SvelteRender.Pkg13Transitions07.Bad.back' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Bad.back

/-- info: 'SvelteRender.Pkg13Transitions07.Has.sp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Has.sp

/-- info: 'SvelteRender.Pkg13Transitions07.D.toZ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.toZ

/-- info: 'SvelteRender.Pkg13Transitions07.D.fail' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.fail

/-- info: 'SvelteRender.Pkg13Transitions07.D.dropX' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.dropX

/-- info: 'SvelteRender.Pkg13Transitions07.New.none_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.New.none_of

/-- info: 'SvelteRender.Pkg13Transitions07.D.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.setRun

/-- info: 'SvelteRender.Pkg13Transitions07.D.deact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.deact

/-- info: 'SvelteRender.Pkg13Transitions07.D.config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.config

/-- info: 'SvelteRender.Pkg13Transitions07.D.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.push

/-- info: 'SvelteRender.Pkg13Transitions07.start_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.start_self

/-- info: 'SvelteRender.Pkg13Transitions07.D.launch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.launch

/-- info: 'SvelteRender.Pkg13Transitions07.launch_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.launch_self

/-- info: 'SvelteRender.Pkg13Transitions07.D.runTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.runTransition

/-- info: 'SvelteRender.Pkg13Transitions07.D.setIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.setIn

/-- info: 'SvelteRender.Pkg13Transitions07.D.setOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.setOut

/-- info: 'SvelteRender.Pkg13Transitions07.rt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.rt_of

/-- info: 'SvelteRender.Pkg13Transitions07.nn_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.nn_of

/-- info: 'SvelteRender.Pkg13Transitions07.Ok7.quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Ok7.quiet

/-- info: 'SvelteRender.Pkg13Transitions07.D.transitionIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.transitionIn

/-- info: 'SvelteRender.Pkg13Transitions07.D.transitionOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.transitionOut

/-- info: 'SvelteRender.Pkg13Transitions07.D.stopAnim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.stopAnim

/-- info: 'SvelteRender.Pkg13Transitions07.D.animate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.animate

/-- info: 'SvelteRender.Pkg13Transitions07.D.doTask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.D.doTask

/-- info: 'SvelteRender.Pkg13Transitions07.DD.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.DD.trans

/-- info: 'SvelteRender.Pkg13Transitions07.DD.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.DD.of_eq

/-- info: 'SvelteRender.Pkg13Transitions07.DD.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.DD.refl

/-- info: 'SvelteRender.Pkg13Transitions07.dd_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.dd_stop

/-- info: 'SvelteRender.Pkg13Transitions07.dd_anim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.dd_anim

/-- info: 'SvelteRender.Pkg13Transitions07.dd_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.dd_el

/-- info: 'SvelteRender.Pkg13Transitions07.dd_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.dd_L

/-- info: 'SvelteRender.Pkg13Transitions07.dd_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.dd_U

/-- info: 'SvelteRender.Pkg13Transitions07.dd_sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.dd_sweepL

/-- info: 'SvelteRender.Pkg13Transitions07.dd_sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.dd_sweepU

/-- info: 'SvelteRender.Pkg13Transitions07.dd_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.dd_sweep

/-- info: 'SvelteRender.Pkg13Transitions07.dd_failCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.dd_failCheck

/-- info: 'SvelteRender.Pkg13Transitions07.Lg.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Lg.refl

/-- info: 'SvelteRender.Pkg13Transitions07.Lg.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Lg.trans

/-- info: 'SvelteRender.Pkg13Transitions07.Lg.ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Lg.ext

/-- info: 'SvelteRender.Pkg13Transitions07.Lg.ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Lg.ok

/-- info: 'SvelteRender.Pkg13Transitions07.Reset.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Reset.mono

/-- info: 'SvelteRender.Pkg13Transitions07.Bad.fr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Bad.fr

/-- info: 'SvelteRender.Pkg13Transitions07.Bd.fr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Bd.fr

/-- info: 'SvelteRender.Pkg13Transitions07.Bd.sp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Bd.sp

/-- info: 'SvelteRender.Pkg13Transitions07.Cv.fr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Cv.fr

/-- info: 'SvelteRender.Pkg13Transitions07.Cv.sp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Cv.sp

/-- info: 'SvelteRender.Pkg13Transitions07.Has.fr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Has.fr

/-- info: 'SvelteRender.Pkg13Transitions07.Kt.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Kt.keep

/-- info: 'SvelteRender.Pkg13Transitions07.Kt.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Kt.left

/-- info: 'SvelteRender.Pkg13Transitions07.Kt.right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Kt.right

/-- info: 'SvelteRender.Pkg13Transitions07.Kt.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Kt.append

/-- info: 'SvelteRender.Pkg13Transitions07.ok7_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.ok7_of

/-- info: 'SvelteRender.Pkg13Transitions07.alive_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.alive_of

/-- info: 'SvelteRender.Pkg13Transitions07.J.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.J.next

/-- info: 'SvelteRender.Pkg13Transitions07.J.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.J.seq

/-- info: 'SvelteRender.Pkg13Transitions07.inFold7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.inFold7

/-- info: 'SvelteRender.Pkg13Transitions07.outFold7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.outFold7

/-- info: 'SvelteRender.Pkg13Transitions07.Kt.good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Kt.good

/-- info: 'SvelteRender.Pkg13Transitions07.pauseUnit_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.pauseUnit_7

/-- info: 'SvelteRender.Pkg13Transitions07.resumeUnit_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.resumeUnit_7

/-- info: 'SvelteRender.Pkg13Transitions07.mapU_7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.mapU_7

/-- info: 'SvelteRender.Pkg13Transitions07.addU_7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.addU_7

/-- info: 'SvelteRender.Pkg13Transitions07.blockUpd_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.blockUpd_7

/-- info: 'SvelteRender.Pkg13Transitions07.create_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.create_7

/-- info: 'SvelteRender.Pkg13Transitions07.animateItems_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.animateItems_7

/-- info: 'SvelteRender.Pkg13Transitions07.updL_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.updL_7

/-- info: 'SvelteRender.Pkg13Transitions07.Fwd.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Fwd.refl

/-- info: 'SvelteRender.Pkg13Transitions07.Fwd.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Fwd.seq

/-- info: 'SvelteRender.Pkg13Transitions07.cl_lvI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.cl_lvI

/-- info: 'SvelteRender.Pkg13Transitions07.fwd_sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.fwd_sweepL

/-- info: 'SvelteRender.Pkg13Transitions07.fwd_sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.fwd_sweepU

/-- info: 'SvelteRender.Pkg13Transitions07.Kt.sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Kt.sweep

/-- info: 'SvelteRender.Pkg13Transitions07.Kt.sp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Kt.sp

/-- info: 'SvelteRender.Pkg13Transitions07.Kt.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Kt.same

/-- info: 'SvelteRender.Pkg13Transitions07.Kt.base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Kt.base

/-- info: 'SvelteRender.Pkg13Transitions07.Kt.start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Kt.start

/-- info: 'SvelteRender.Pkg13Transitions07.start_sp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.start_sp

/-- info: 'SvelteRender.Pkg13Transitions07.doTask_sp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.doTask_sp

/-- info: 'SvelteRender.Pkg13Transitions07.drain1_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.drain1_7

/-- info: 'SvelteRender.Pkg13Transitions07.drain_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.drain_7

/-- info: 'SvelteRender.Pkg13Transitions07.cp_inactive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.cp_inactive

/-- info: 'SvelteRender.Pkg13Transitions07.lg_stepAt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.lg_stepAt

/-- info: 'SvelteRender.Pkg13Transitions07.settle_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.settle_7

/-- info: 'SvelteRender.Pkg13Transitions07.runEffs_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.runEffs_7

/-- info: 'SvelteRender.Pkg13Transitions07.finish_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.finish_7

/-- info: 'SvelteRender.Pkg13Transitions07.finish_tree7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.finish_tree7

/-- info: 'SvelteRender.Pkg13Transitions07.flush_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.flush_7

/-- info: 'SvelteRender.Pkg13Transitions07.reach_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.reach_7

/-- info: 'SvelteRender.Pkg13Transitions07.env_abortOpt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_abortOpt

/-- info: 'SvelteRender.Pkg13Transitions07.env_deact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_deact

/-- info: 'SvelteRender.Pkg13Transitions07.env_decr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_decr

/-- info: 'SvelteRender.Pkg13Transitions07.env_config' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_config

/-- info: 'SvelteRender.Pkg13Transitions07.env_finish1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_finish1

/-- info: 'SvelteRender.Pkg13Transitions07.env_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_start

/-- info: 'SvelteRender.Pkg13Transitions07.env_launch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_launch

/-- info: 'SvelteRender.Pkg13Transitions07.env_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_run

/-- info: 'SvelteRender.Pkg13Transitions07.env_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_in

/-- info: 'SvelteRender.Pkg13Transitions07.env_doTask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_doTask

/-- info: 'SvelteRender.Pkg13Transitions07.instL_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.instL_env

/-- info: 'SvelteRender.Pkg13Transitions07.env_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_out

/-- info: 'SvelteRender.Pkg13Transitions07.env_stop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_stop

/-- info: 'SvelteRender.Pkg13Transitions07.env_anim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_anim

/-- info: 'SvelteRender.Pkg13Transitions07.env_foldl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_foldl

/-- info: 'SvelteRender.Pkg13Transitions07.env_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_create

/-- info: 'SvelteRender.Pkg13Transitions07.env_pause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_pause

/-- info: 'SvelteRender.Pkg13Transitions07.env_resume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_resume

/-- info: 'SvelteRender.Pkg13Transitions07.env_mapU' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_mapU

/-- info: 'SvelteRender.Pkg13Transitions07.mem_mapU' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.mem_mapU

/-- info: 'SvelteRender.Pkg13Transitions07.env_addU' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_addU

/-- info: 'SvelteRender.Pkg13Transitions07.mem_addU' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.mem_addU

/-- info: 'SvelteRender.Pkg13Transitions07.env_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_block

/-- info: 'SvelteRender.Pkg13Transitions07.block_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.block_keeps

/-- info: 'SvelteRender.Pkg13Transitions07.env_items' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_items

/-- info: 'SvelteRender.Pkg13Transitions07.env_updL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_updL

/-- info: 'SvelteRender.Pkg13Transitions07.env_finishR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_finishR

/-- info: 'SvelteRender.Pkg13Transitions07.env_destroyFold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_destroyFold

/-- info: 'SvelteRender.Pkg13Transitions07.env_destroyEl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_destroyEl

/-- info: 'SvelteRender.Pkg13Transitions07.env_destroyL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_destroyL

/-- info: 'SvelteRender.Pkg13Transitions07.env_destroyU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_destroyU

/-- info: 'SvelteRender.Pkg13Transitions07.env_sweepL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_sweepL

/-- info: 'SvelteRender.Pkg13Transitions07.env_sweepU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_sweepU

/-- info: 'SvelteRender.Pkg13Transitions07.env_settle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_settle

/-- info: 'SvelteRender.Pkg13Transitions07.env_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.env_finish

/-- info: 'SvelteRender.Pkg13Transitions07.updL_rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.updL_rest

/-- info: 'SvelteRender.Pkg13Transitions07.updL_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.updL_keeps

/-- info: 'SvelteRender.Pkg13Transitions07.mem_sweepU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.mem_sweepU

/-- info: 'SvelteRender.Pkg13Transitions07.Shn.sweepL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Shn.sweepL

/-- info: 'SvelteRender.Pkg13Transitions07.Shn.sweep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Shn.sweep

/-- info: 'SvelteRender.Pkg13Transitions07.fail_abortOpt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.fail_abortOpt

/-- info: 'SvelteRender.Pkg13Transitions07.fail_deact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.fail_deact

/-- info: 'SvelteRender.Pkg13Transitions07.fail_decr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.fail_decr

/-- info: 'SvelteRender.Pkg13Transitions07.fail_config' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.fail_config

/-- info: 'SvelteRender.Pkg13Transitions07.fail_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.fail_finish

/-- info: 'SvelteRender.Pkg13Transitions07.fail_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.fail_start

/-- info: 'SvelteRender.Pkg13Transitions07.fail_launch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.fail_launch

/-- info: 'SvelteRender.Pkg13Transitions07.fail_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.fail_run

/-- info: 'SvelteRender.Pkg13Transitions07.fail_doTask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.fail_doTask

/-- info: 'SvelteRender.Pkg13Transitions07.Keep.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Keep.trans

/-- info: 'SvelteRender.Pkg13Transitions07.Keep.of_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Keep.of_eq

/-- info: 'SvelteRender.Pkg13Transitions07.Keep.foldl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Keep.foldl

/-- info: 'SvelteRender.Pkg13Transitions07.keep_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.keep_sweep

/-- info: 'SvelteRender.Pkg13Transitions07.keep_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.keep_in

/-- info: 'SvelteRender.Pkg13Transitions07.keep_stepAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.keep_stepAt

/-- info: 'SvelteRender.Pkg13Transitions07.keep_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.keep_settle

/-- info: 'SvelteRender.Pkg13Transitions07.keep_drain1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.keep_drain1

/-- info: 'SvelteRender.Pkg13Transitions07.keep_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.keep_finish

/-- info: 'SvelteRender.Pkg13Transitions07.flush_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.flush_kept

/-- info: 'SvelteRender.Pkg13Transitions07.frame_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.frame_kept

/-- info: 'SvelteRender.Pkg13Transitions07.shn_man' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.shn_man

/-- info: 'SvelteRender.Pkg13Transitions07.shn_lv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.shn_lv

/-- info: 'SvelteRender.Pkg13Transitions07.shown_not_removing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.shown_not_removing

/-- info: 'SvelteRender.Pkg13Transitions07.reach_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.reach_d

/-- info: 'SvelteRender.Pkg13Transitions07.mgr_alive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.mgr_alive

/-- info: 'SvelteRender.Pkg13Transitions07.flush_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.flush_old

/-- info: 'SvelteRender.Pkg13Transitions07.flush_failed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.flush_failed

/-- info: 'SvelteRender.Pkg13Transitions07.shown_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.shown_again

/-- info: 'SvelteRender.Pkg13Transitions07.removing_outro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.removing_outro

/-- info: 'SvelteRender.Pkg13Transitions07.same_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.same_dir

/-- info: 'SvelteRender.Pkg13Transitions07.no_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.no_final

/-- info: 'SvelteRender.Pkg13Transitions07.aborted_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.aborted_silent

/-- info: 'SvelteRender.Pkg13Transitions07.fabs_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.fabs_neg

/-- info: 'SvelteRender.Pkg13Transitions07.reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.reversal

/-- info: 'SvelteRender.Pkg13Transitions07.intro_to_outro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.intro_to_outro

/-- info: 'SvelteRender.Pkg13Transitions07.outro_to_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.outro_to_intro

/-- info: 'SvelteRender.Pkg13Transitions07.shown_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.shown_stays

/-- info: 'SvelteRender.Pkg13Transitions07.play_dur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.play_dur

/-- info: 'SvelteRender.Pkg13Transitions07.reverse_delay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.reverse_delay

/-- info: 'SvelteRender.Pkg13Transitions07.direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.direction

/-- info: 'SvelteRender.Pkg13Transitions07.out_leaves_in' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.out_leaves_in

/-- info: 'SvelteRender.Pkg13Transitions07.runTransition_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.runTransition_new

/-- info: 'SvelteRender.Pkg13Transitions07.provides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.provides

/-- info: 'SvelteRender.Pkg13Transitions07.end_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.end_event

/-- info: 'SvelteRender.Pkg13Transitions07.in_continues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.in_continues

/-- info: 'SvelteRender.Pkg13Transitions07.inout_restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.inout_restart

/-- info: 'SvelteRender.Pkg13Transitions07.stop_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.stop_held

/-- info: 'SvelteRender.Pkg13Transitions07.removing_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.removing_of

/-- info: 'SvelteRender.Pkg13Transitions07.sel_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.sel_of

/-- info: 'SvelteRender.Pkg13Transitions07.get_mgr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.get_mgr

/-- info: 'SvelteRender.Pkg13Transitions07.s7_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.s7_eq

/-- info: 'SvelteRender.Pkg13Transitions07.instL_kid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.instL_kid

/-- info: 'SvelteRender.Pkg13Transitions07.instL_prog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.instL_prog

/-- info: 'SvelteRender.Pkg13Transitions07.mount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.mount_eq

/-- info: 'SvelteRender.Pkg13Transitions07.updL_kid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.updL_kid

/-- info: 'SvelteRender.Pkg13Transitions07.updL_prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.updL_prog

/-- info: 'SvelteRender.Pkg13Transitions07.flush_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.flush_eq

/-- info: 'SvelteRender.Pkg13Transitions07.reachMount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.reachMount

/-- info: 'SvelteRender.Pkg13Transitions07.reachFlush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.reachFlush

/-- info: 'SvelteRender.Pkg13Transitions07.q0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.q0

/-- info: 'SvelteRender.Pkg13Transitions07.q1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.q1

/-- info: 'SvelteRender.Pkg13Transitions07.q2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.q2

/-- info: 'SvelteRender.Pkg13Transitions07.q3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.q3

/-- info: 'SvelteRender.Pkg13Transitions07.q4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.q4

/-- info: 'SvelteRender.Pkg13Transitions07.i5_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.i5_eq

/-- info: 'SvelteRender.Pkg13Transitions07.Go.of_dir' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.of_dir

/-- info: 'SvelteRender.Pkg13Transitions07.Go.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.of_eq

/-- info: 'SvelteRender.Pkg13Transitions07.Go.setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.setMgr

/-- info: 'SvelteRender.Pkg13Transitions07.Go.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.refl

/-- info: 'SvelteRender.Pkg13Transitions07.Go.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.trans

/-- info: 'SvelteRender.Pkg13Transitions07.Go.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.setRun

/-- info: 'SvelteRender.Pkg13Transitions07.Go.abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.abort

/-- info: 'SvelteRender.Pkg13Transitions07.Go.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.abortOpt

/-- info: 'SvelteRender.Pkg13Transitions07.Go.deact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.deact

/-- info: 'SvelteRender.Pkg13Transitions07.Go.decr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.decr

/-- info: 'SvelteRender.Pkg13Transitions07.Go.config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.config

/-- info: 'SvelteRender.Pkg13Transitions07.Go.logs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.logs

/-- info: 'SvelteRender.Pkg13Transitions07.Go.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.finish

/-- info: 'SvelteRender.Pkg13Transitions07.Wt.set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Wt.set

/-- info: 'SvelteRender.Pkg13Transitions07.Wt.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Wt.abortOpt

/-- info: 'SvelteRender.Pkg13Transitions07.Wt.deact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Wt.deact

/-- info: 'SvelteRender.Pkg13Transitions07.Go.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.start

/-- info: 'SvelteRender.Pkg13Transitions07.Go.launch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.launch

/-- info: 'SvelteRender.Pkg13Transitions07.Go.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Go.run

/-- info: 'SvelteRender.Pkg13Transitions07.Gs.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Gs.refl

/-- info: 'SvelteRender.Pkg13Transitions07.Gs.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Gs.trans

/-- info: 'SvelteRender.Pkg13Transitions07.effs_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.effs_run

/-- info: 'SvelteRender.Pkg13Transitions07.gs_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.gs_in

/-- info: 'SvelteRender.Pkg13Transitions07.gs_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.gs_out

/-- info: 'SvelteRender.Pkg13Transitions07.gs_foldl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.gs_foldl

/-- info: 'SvelteRender.Pkg13Transitions07.gs_anim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.gs_anim

/-- info: 'SvelteRender.Pkg13Transitions07.gs_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.gs_items

/-- info: 'SvelteRender.Pkg13Transitions07.Nw.seq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Nw.seq

/-- info: 'SvelteRender.Pkg13Transitions07.Nw.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Nw.nil

/-- info: 'SvelteRender.Pkg13Transitions07.nw_el' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.nw_el

/-- info: 'SvelteRender.Pkg13Transitions07.nw_instL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.nw_instL

/-- info: 'SvelteRender.Pkg13Transitions07.gs_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.gs_create

/-- info: 'SvelteRender.Pkg13Transitions07.gs_pause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.gs_pause

/-- info: 'SvelteRender.Pkg13Transitions07.gs_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.gs_resume

/-- info: 'SvelteRender.Pkg13Transitions07.gs_mapU' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.gs_mapU

/-- info: 'SvelteRender.Pkg13Transitions07.kids_mapU' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.kids_mapU

/-- info: 'SvelteRender.Pkg13Transitions07.gs_addU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.gs_addU

/-- info: 'SvelteRender.Pkg13Transitions07.Lm.unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.Lm.unit

/-- info: 'SvelteRender.Pkg13Transitions07.gs_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.gs_block

/-- info: 'SvelteRender.Pkg13Transitions07.gs_updL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.gs_updL

/-- info: 'SvelteRender.Pkg13Transitions07.go_destroyFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.go_destroyFold

/-- info: 'SvelteRender.Pkg13Transitions07.go_destroyEl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.go_destroyEl

/-- info: 'SvelteRender.Pkg13Transitions07.go_destroyL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.go_destroyL

/-- info: 'SvelteRender.Pkg13Transitions07.go_destroyU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.go_destroyU

/-- info: 'SvelteRender.Pkg13Transitions07.go_sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.go_sweepL

/-- info: 'SvelteRender.Pkg13Transitions07.go_sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.go_sweepU

/-- info: 'SvelteRender.Pkg13Transitions07.go_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.go_sweep

/-- info: 'SvelteRender.Pkg13Transitions07.go_failCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.go_failCheck

/-- info: 'SvelteRender.Pkg13Transitions07.go_doTask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.go_doTask

/-- info: 'SvelteRender.Pkg13Transitions07.go_drainL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.go_drainL

/-- info: 'SvelteRender.Pkg13Transitions07.go_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.go_drain

/-- info: 'SvelteRender.Pkg13Transitions07.go_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.go_settle

/-- info: 'SvelteRender.Pkg13Transitions07.go_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.go_finish

/-- info: 'SvelteRender.Pkg13Transitions07.flush_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.flush_go

/-- info: 'SvelteRender.Pkg13Transitions07.frame_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.frame_go

/-- info: 'SvelteRender.Pkg13Transitions07.flush_plays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.flush_plays

/-- info: 'SvelteRender.Pkg13Transitions07.frame_plays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.frame_plays

/-- info: 'SvelteRender.Pkg13Transitions07.delay_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.delay_keeps

/-- info: 'SvelteRender.Pkg13Transitions07.in_untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.in_untouched

/-- info: 'SvelteRender.Pkg13Transitions07.in_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.in_frames

/-- info: 'SvelteRender.Pkg13Transitions07.in_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.in_one

/-- info: 'SvelteRender.Pkg13Transitions07.shn_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.shn_of

/-- info: 'SvelteRender.Pkg13Transitions07.i3_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions07.i3_eq
