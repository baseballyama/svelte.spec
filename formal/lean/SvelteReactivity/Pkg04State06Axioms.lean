/-
  Annex D.1, package 04-state-06 (sec-state-unsafe-mutation, sec-state-modules, sec-state-passing): axiom audit of
  the theorems of `Pkg04State06*.lean`. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example
  `sorryAx`. The checks of `Pkg04State06Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg04State06Examples

/-- info: 'SvelteReactivity.Pkg04State06.Tm.Der.all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Tm.Der.all

/-- info: 'SvelteReactivity.Pkg04State06.LV.Der.all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.LV.Der.all

/-- info: 'SvelteReactivity.Pkg04State06.RhoDer.all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.RhoDer.all

/-- info: 'SvelteReactivity.Pkg04State06.Dl.Der.all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Dl.Der.all

/-- info: 'SvelteReactivity.Pkg04State06.RhoDer.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.RhoDer.cons

/-- info: 'SvelteReactivity.Pkg04State06.find_der' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.find_der

/-- info: 'SvelteReactivity.Pkg04State06.all_true' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.all_true

/-- info: 'SvelteReactivity.Pkg04State06.Ret.pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Ret.pure

/-- info: 'SvelteReactivity.Pkg04State06.Ret.throw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Ret.throw

/-- info: 'SvelteReactivity.Pkg04State06.Ret.any' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Ret.any

/-- info: 'SvelteReactivity.Pkg04State06.Ret.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Ret.bind

/-- info: 'SvelteReactivity.Pkg04State06.Ret.bind'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Ret.bind'

/-- info: 'SvelteReactivity.Pkg04State06.bind_congr_all' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.bind_congr_all

/-- info: 'SvelteReactivity.Pkg04State06.bind_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.bind_known

/-- info: 'SvelteReactivity.Pkg04State06.ret_untrack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ret_untrack

/-- info: 'SvelteReactivity.Pkg04State06.ret_inRun' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ret_inRun

/-- info: 'SvelteReactivity.Pkg04State06.ret_attempt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ret_attempt

/-- info: 'SvelteReactivity.Pkg04State06.ret_readB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ret_readB

/-- info: 'SvelteReactivity.Pkg04State06.ret_writeB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ret_writeB

/-- info: 'SvelteReactivity.Pkg04State06.ret_addRcd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ret_addRcd

/-- info: 'SvelteReactivity.Pkg04State06.ret_setP' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ret_setP

/-- info: 'SvelteReactivity.Pkg04State06.ret_delP' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ret_delP

/-- info: 'SvelteReactivity.Pkg04State06.Lg.bindT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Lg.bindT

/-- info: 'SvelteReactivity.Pkg04State06.Lg.toJs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Lg.toJs

/-- info: 'SvelteReactivity.Pkg04State06.Lg.readB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Lg.readB

/-- info: 'SvelteReactivity.Pkg04State06.Lg.writeB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Lg.writeB

/-- info: 'SvelteReactivity.Pkg04State06.Lg.addFld' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Lg.addFld

/-- info: 'SvelteReactivity.Pkg04State06.Lg.addRcd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Lg.addRcd

/-- info: 'SvelteReactivity.Pkg04State06.Lg.getP' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Lg.getP

/-- info: 'SvelteReactivity.Pkg04State06.Lg.ret_getP' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Lg.ret_getP

/-- info: 'SvelteReactivity.Pkg04State06.Lg.setP' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Lg.setP

/-- info: 'SvelteReactivity.Pkg04State06.Lg.delP' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Lg.delP

/-- info: 'SvelteReactivity.Pkg04State06.Lg.evalT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Lg.evalT

/-- info: 'SvelteReactivity.Pkg04State06.Lg.evalDs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Lg.evalDs

/-- info: 'SvelteReactivity.Pkg04State06.Prm.pure'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.pure'

/-- info: 'SvelteReactivity.Pkg04State06.Prm.bumpVersion' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.bumpVersion

/-- info: 'SvelteReactivity.Pkg04State06.Prm.extendLen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.extendLen

/-- info: 'SvelteReactivity.Pkg04State06.Prm.tGet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.tGet

/-- info: 'SvelteReactivity.Pkg04State06.Prm.initial' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.initial

/-- info: 'SvelteReactivity.Pkg04State06.Prm.pget' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.pget

/-- info: 'SvelteReactivity.Pkg04State06.Prm.toLen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.toLen

/-- info: 'SvelteReactivity.Pkg04State06.Prm.truncOne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.truncOne

/-- info: 'SvelteReactivity.Pkg04State06.Prm.truncate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.truncate

/-- info: 'SvelteReactivity.Pkg04State06.Prm.psetTail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.psetTail

/-- info: 'SvelteReactivity.Pkg04State06.Prm.pset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.pset

/-- info: 'SvelteReactivity.Pkg04State06.Prm.callSetter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.callSetter

/-- info: 'SvelteReactivity.Pkg04State06.Prm.psetHit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.psetHit

/-- info: 'SvelteReactivity.Pkg04State06.Prm.psetX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.psetX

/-- info: 'SvelteReactivity.Pkg04State06.Prm.setVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.setVal

/-- info: 'SvelteReactivity.Pkg04State06.Prm.pdelete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.pdelete

/-- info: 'SvelteReactivity.Pkg04State06.Prm.delVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.delVal

/-- info: 'SvelteReactivity.Pkg04State06.Prm.vGet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.vGet

/-- info: 'SvelteReactivity.Pkg04State06.Prm.pushVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.pushVal

/-- info: 'SvelteReactivity.Pkg04State06.Prm.getVar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.getVar

/-- info: 'SvelteReactivity.Pkg04State06.Prm.setVarX' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.setVarX

/-- info: 'SvelteReactivity.Pkg04State06.Prm.stateVar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Prm.stateVar

/-- info: 'SvelteReactivity.Pkg04State06.le_maxBorn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.le_maxBorn

/-- info: 'SvelteReactivity.Pkg04State06.born_lt_newRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.born_lt_newRun

/-- info: 'SvelteReactivity.Pkg04State06.run_lt_newRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.run_lt_newRun

/-- info: 'SvelteReactivity.Pkg04State06.sameRun_nested' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.sameRun_nested

/-- info: 'SvelteReactivity.Pkg04State06.op_inRun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.op_inRun

/-- info: 'SvelteReactivity.Pkg04State06.op_attempt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.op_attempt

/-- info: 'SvelteReactivity.Pkg04State06.fresh_stateVar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.fresh_stateVar

/-- info: 'SvelteReactivity.Pkg04State06.op_print' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.op_print

/-- info: 'SvelteReactivity.Pkg04State06.lg_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.lg_op

/-- info: 'SvelteReactivity.Pkg04State06.op_evalT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.op_evalT

/-- info: 'SvelteReactivity.Pkg04State06.op_evalDs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.op_evalDs

/-- info: 'SvelteReactivity.Pkg04State06.Born.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Born.refl

/-- info: 'SvelteReactivity.Pkg04State06.Born.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Born.trans

/-- info: 'SvelteReactivity.Pkg04State06.OwnAt.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.OwnAt.keep

/-- info: 'SvelteReactivity.Pkg04State06.OwnAt.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.OwnAt.bind

/-- info: 'SvelteReactivity.Pkg04State06.OwnAt.newSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.OwnAt.newSrc

/-- info: 'SvelteReactivity.Pkg04State06.OwnAt.addSource' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.OwnAt.addSource

/-- info: 'SvelteReactivity.Pkg04State06.OwnAt.pure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.OwnAt.pure

/-- info: 'SvelteReactivity.Pkg04State06.OwnAt.createProp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.OwnAt.createProp

/-- info: 'SvelteReactivity.Pkg04State06.OwnAt.mkProxyO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.OwnAt.mkProxyO

/-- info: 'SvelteReactivity.Pkg04State06.OwnAt.proxifyO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.OwnAt.proxifyO

/-- info: 'SvelteReactivity.Pkg04State06.prm_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.prm_own

/-- info: 'SvelteReactivity.Pkg04State06.ownInv_begin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ownInv_begin

/-- info: 'SvelteReactivity.Pkg04State06.own_inRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.own_inRun

/-- info: 'SvelteReactivity.Pkg04State06.own_untrack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.own_untrack

/-- info: 'SvelteReactivity.Pkg04State06.own_attempt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.own_attempt

/-- info: 'SvelteReactivity.Pkg04State06.lg_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.lg_own

/-- info: 'SvelteReactivity.Pkg04State06.own_evalT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.own_evalT

/-- info: 'SvelteReactivity.Pkg04State06.own_evalDs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.own_evalDs

/-- info: 'SvelteReactivity.Pkg04State06.Free.check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Free.check

/-- info: 'SvelteReactivity.Pkg04State06.Free.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Free.same

/-- info: 'SvelteReactivity.Pkg04State06.quiet_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.quiet_bind

/-- info: 'SvelteReactivity.Pkg04State06.quiet_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.quiet_total

/-- info: 'SvelteReactivity.Pkg04State06.proxifyO_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.proxifyO_total

/-- info: 'SvelteReactivity.Pkg04State06.createProp_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.createProp_total

/-- info: 'SvelteReactivity.Pkg04State06.prm_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.prm_quiet

/-- info: 'SvelteReactivity.Pkg04State06.quiet_untrack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.quiet_untrack

/-- info: 'SvelteReactivity.Pkg04State06.Free.untrack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Free.untrack

/-- info: 'SvelteReactivity.Pkg04State06.quiet_inRun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.quiet_inRun

/-- info: 'SvelteReactivity.Pkg04State06.quiet_attempt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.quiet_attempt

/-- info: 'SvelteReactivity.Pkg04State06.lg_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.lg_quiet

/-- info: 'SvelteReactivity.Pkg04State06.quiet_evalT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.quiet_evalT

/-- info: 'SvelteReactivity.Pkg04State06.bind_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.bind_ok

/-- info: 'SvelteReactivity.Pkg04State06.bind_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.bind_err

/-- info: 'SvelteReactivity.Pkg04State06.bind_ok_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.bind_ok_err

/-- info: 'SvelteReactivity.Pkg04State06.reaches_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.reaches_err

/-- info: 'SvelteReactivity.Pkg04State06.runs_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.runs_own

/-- info: 'SvelteReactivity.Pkg04State06.reaches_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.reaches_own

/-- info: 'SvelteReactivity.Pkg04State06.setVal_foreign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setVal_foreign

/-- info: 'SvelteReactivity.Pkg04State06.delVal_foreign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.delVal_foreign

/-- info: 'SvelteReactivity.Pkg04State06.NotMine.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.NotMine.same

/-- info: 'SvelteReactivity.Pkg04State06.foreign_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.foreign_throws

/-- info: 'SvelteReactivity.Pkg04State06.old_source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.old_source

/-- info: 'SvelteReactivity.Pkg04State06.old_proxy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.old_proxy

/-- info: 'SvelteReactivity.Pkg04State06.kindIn_guarded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.kindIn_guarded

/-- info: 'SvelteReactivity.Pkg04State06.Versions.of_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Versions.of_wf

/-- info: 'SvelteReactivity.Pkg04State06.template_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.template_unsafe

/-- info: 'SvelteReactivity.Pkg04State06.reaction_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.reaction_fails

/-- info: 'SvelteReactivity.Pkg04State06.template_reaction_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.template_reaction_fails

/-- info: 'SvelteReactivity.Pkg04State06.effect_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.effect_ok

/-- info: 'SvelteReactivity.Pkg04State06.handler_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.handler_ok

/-- info: 'SvelteReactivity.Pkg04State06.untrack_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.untrack_ok

/-- info: 'SvelteReactivity.Pkg04State06.untrack_restores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.untrack_restores

/-- info: 'SvelteReactivity.Pkg04State06.checkMutation_flag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.checkMutation_flag

/-- info: 'SvelteReactivity.Pkg04State06.runesFlag_runes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.runesFlag_runes

/-- info: 'SvelteReactivity.Pkg04State06.ret_evalT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ret_evalT

/-- info: 'SvelteReactivity.Pkg04State06.bind_congr_ret' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.bind_congr_ret

/-- info: 'SvelteReactivity.Pkg04State06.evalT_loaded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.evalT_loaded

/-- info: 'SvelteReactivity.Pkg04State06.mode_irrelevant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.mode_irrelevant

/-- info: 'SvelteReactivity.Pkg04State06.mode_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.mode_runes

/-- info: 'SvelteReactivity.Pkg04State06.mode_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.mode_legacy

/-- info: 'SvelteReactivity.Pkg04State06.Plain.own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Plain.own

/-- info: 'SvelteReactivity.Pkg04State06.Region.version' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Region.version

/-- info: 'SvelteReactivity.Pkg04State06.Region.runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Region.runs

/-- info: 'SvelteReactivity.Pkg04State06.OwnV.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.OwnV.same

/-- info: 'SvelteReactivity.Pkg04State06.Region.keepV' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Region.keepV

/-- info: 'SvelteReactivity.Pkg04State06.At.ret' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.At.ret

/-- info: 'SvelteReactivity.Pkg04State06.At.pure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.At.pure

/-- info: 'SvelteReactivity.Pkg04State06.At.typeError' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.At.typeError

/-- info: 'SvelteReactivity.Pkg04State06.At.rangeError' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.At.rangeError

/-- info: 'SvelteReactivity.Pkg04State06.At.imp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.At.imp

/-- info: 'SvelteReactivity.Pkg04State06.At.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.At.bind

/-- info: 'SvelteReactivity.Pkg04State06.At.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.At.of

/-- info: 'SvelteReactivity.Pkg04State06.getH_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.getH_at

/-- info: 'SvelteReactivity.Pkg04State06.peekS_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.peekS_at

/-- info: 'SvelteReactivity.Pkg04State06.getS_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.getS_at

/-- info: 'SvelteReactivity.Pkg04State06.getVar_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.getVar_at

/-- info: 'SvelteReactivity.Pkg04State06.region_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.region_set

/-- info: 'SvelteReactivity.Pkg04State06.setS_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setS_at

/-- info: 'SvelteReactivity.Pkg04State06.setSrc_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setSrc_at

/-- info: 'SvelteReactivity.Pkg04State06.check_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.check_at

/-- info: 'SvelteReactivity.Pkg04State06.region_grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.region_grow

/-- info: 'SvelteReactivity.Pkg04State06.cur_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.cur_new

/-- info: 'SvelteReactivity.Pkg04State06.newSrc_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.newSrc_at

/-- info: 'SvelteReactivity.Pkg04State06.addSource_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.addSource_at

/-- info: 'SvelteReactivity.Pkg04State06.createProp_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.createProp_at

/-- info: 'SvelteReactivity.Pkg04State06.addPrx_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.addPrx_at

/-- info: 'SvelteReactivity.Pkg04State06.mkProxyO_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.mkProxyO_eq

/-- info: 'SvelteReactivity.Pkg04State06.mkProxyO_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.mkProxyO_at

/-- info: 'SvelteReactivity.Pkg04State06.proxifyO_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.proxifyO_at

/-- info: 'SvelteReactivity.Pkg04State06.proxify_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.proxify_at

/-- info: 'SvelteReactivity.Pkg04State06.objs_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.objs_at

/-- info: 'SvelteReactivity.Pkg04State06.alloc_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.alloc_at

/-- info: 'SvelteReactivity.Pkg04State06.mem_putKey' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.mem_putKey

/-- info: 'SvelteReactivity.Pkg04State06.lset_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.lset_length

/-- info: 'SvelteReactivity.Pkg04State06.objWrite_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.objWrite_at

/-- info: 'SvelteReactivity.Pkg04State06.objSet_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.objSet_at

/-- info: 'SvelteReactivity.Pkg04State06.objDel_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.objDel_at

/-- info: 'SvelteReactivity.Pkg04State06.srcOf_mem'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.srcOf_mem'

/-- info: 'SvelteReactivity.Pkg04State06.propOf_mem'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.propOf_mem'

/-- info: 'SvelteReactivity.Pkg04State06.SrcsOwned.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.SrcsOwned.of

/-- info: 'SvelteReactivity.Pkg04State06.SrcsOwned.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.SrcsOwned.same

/-- info: 'SvelteReactivity.Pkg04State06.Region.keepPrx' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Region.keepPrx

/-- info: 'SvelteReactivity.Pkg04State06.Region.srcs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Region.srcs

/-- info: 'SvelteReactivity.Pkg04State06.decode_own' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.decode_own

/-- info: 'SvelteReactivity.Pkg04State06.fns_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.fns_at

/-- info: 'SvelteReactivity.Pkg04State06.toPrim_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.toPrim_at

/-- info: 'SvelteReactivity.Pkg04State06.tGet_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.tGet_at

/-- info: 'SvelteReactivity.Pkg04State06.initial_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.initial_at

/-- info: 'SvelteReactivity.Pkg04State06.pget_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.pget_at

/-- info: 'SvelteReactivity.Pkg04State06.kind_wrapper' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.kind_wrapper

/-- info: 'SvelteReactivity.Pkg04State06.vGet_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.vGet_at

/-- info: 'SvelteReactivity.Pkg04State06.bumpV_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.bumpV_ne

/-- info: 'SvelteReactivity.Pkg04State06.bumpV_own' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.bumpV_own

/-- info: 'SvelteReactivity.Pkg04State06.bumpVersion_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.bumpVersion_at

/-- info: 'SvelteReactivity.Pkg04State06.toLen_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.toLen_at

/-- info: 'SvelteReactivity.Pkg04State06.truncOne_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.truncOne_at

/-- info: 'SvelteReactivity.Pkg04State06.truncate_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.truncate_at

/-- info: 'SvelteReactivity.Pkg04State06.extendLen_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.extendLen_at

/-- info: 'SvelteReactivity.Pkg04State06.grow_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.grow_at

/-- info: 'SvelteReactivity.Pkg04State06.callSetter_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.callSetter_at

/-- info: 'SvelteReactivity.Pkg04State06.psetTail_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.psetTail_at

/-- info: 'SvelteReactivity.Pkg04State06.pset_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.pset_at

/-- info: 'SvelteReactivity.Pkg04State06.psetX_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.psetX_at

/-- info: 'SvelteReactivity.Pkg04State06.setVal_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setVal_at

/-- info: 'SvelteReactivity.Pkg04State06.pdelete_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.pdelete_at

/-- info: 'SvelteReactivity.Pkg04State06.delVal_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.delVal_at

/-- info: 'SvelteReactivity.Pkg04State06.pushVal_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.pushVal_at

/-- info: 'SvelteReactivity.Pkg04State06.conv_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.conv_at

/-- info: 'SvelteReactivity.Pkg04State06.setVarX_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setVarX_at

/-- info: 'SvelteReactivity.Pkg04State06.stateVar_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.stateVar_at

/-- info: 'SvelteReactivity.Pkg04State06.check_owned' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.check_owned

/-- info: 'SvelteReactivity.Pkg04State06.local_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.local_check

/-- info: 'SvelteReactivity.Pkg04State06.local_var_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.local_var_ok

/-- info: 'SvelteReactivity.Pkg04State06.VTy.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.VTy.mono

/-- info: 'SvelteReactivity.Pkg04State06.ETy.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ETy.mono

/-- info: 'SvelteReactivity.Pkg04State06.VTy.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.VTy.same

/-- info: 'SvelteReactivity.Pkg04State06.ETy.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ETy.same

/-- info: 'SvelteReactivity.Pkg04State06.ETy.find' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ETy.find

/-- info: 'SvelteReactivity.Pkg04State06.VTy.member' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.VTy.member

/-- info: 'SvelteReactivity.Pkg04State06.VTy.toVal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.VTy.toVal

/-- info: 'SvelteReactivity.Pkg04State06.toJs_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.toJs_at

/-- info: 'SvelteReactivity.Pkg04State06.VTy.ownV' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.VTy.ownV

/-- info: 'SvelteReactivity.Pkg04State06.readB_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.readB_at

/-- info: 'SvelteReactivity.Pkg04State06.writeB_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.writeB_at

/-- info: 'SvelteReactivity.Pkg04State06.region_untrack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.region_untrack

/-- info: 'SvelteReactivity.Pkg04State06.region_log' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.region_log

/-- info: 'SvelteReactivity.Pkg04State06.untrack_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.untrack_at

/-- info: 'SvelteReactivity.Pkg04State06.attempt_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.attempt_at

/-- info: 'SvelteReactivity.Pkg04State06.print_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.print_at

/-- info: 'SvelteReactivity.Pkg04State06.typed_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.typed_at

/-- info: 'SvelteReactivity.Pkg04State06.region_begin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.region_begin

/-- info: 'SvelteReactivity.Pkg04State06.outer_ty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.outer_ty

/-- info: 'SvelteReactivity.Pkg04State06.local_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.local_ok

/-- info: 'SvelteReactivity.Pkg04State06.SrcGrow.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.SrcGrow.trans

/-- info: 'SvelteReactivity.Pkg04State06.SrcAt.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.SrcAt.keep

/-- info: 'SvelteReactivity.Pkg04State06.SrcAt.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.SrcAt.bind

/-- info: 'SvelteReactivity.Pkg04State06.SrcAt.newSrc_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.SrcAt.newSrc_eq

/-- info: 'SvelteReactivity.Pkg04State06.SrcAt.newSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.SrcAt.newSrc

/-- info: 'SvelteReactivity.Pkg04State06.SrcAt.createProp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.SrcAt.createProp

/-- info: 'SvelteReactivity.Pkg04State06.SrcAt.mkProxyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.SrcAt.mkProxyO

/-- info: 'SvelteReactivity.Pkg04State06.SrcAt.proxifyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.SrcAt.proxifyO

/-- info: 'SvelteReactivity.Pkg04State06.prm_src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.prm_src

/-- info: 'SvelteReactivity.Pkg04State06.srcInv_begin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.srcInv_begin

/-- info: 'SvelteReactivity.Pkg04State06.src_inRun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.src_inRun

/-- info: 'SvelteReactivity.Pkg04State06.src_untrack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.src_untrack

/-- info: 'SvelteReactivity.Pkg04State06.src_attempt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.src_attempt

/-- info: 'SvelteReactivity.Pkg04State06.lg_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.lg_src

/-- info: 'SvelteReactivity.Pkg04State06.src_evalT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.src_evalT

/-- info: 'SvelteReactivity.Pkg04State06.src_evalDs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.src_evalDs

/-- info: 'SvelteReactivity.Pkg04State06.Mono.bindFirst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Mono.bindFirst

/-- info: 'SvelteReactivity.Pkg04State06.Mono.bindAfter' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Mono.bindAfter

/-- info: 'SvelteReactivity.Pkg04State06.Mono.reaches' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Mono.reaches

/-- info: 'SvelteReactivity.Pkg04State06.mono_gets' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.mono_gets

/-- info: 'SvelteReactivity.Pkg04State06.changes_after' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.changes_after

/-- info: 'SvelteReactivity.Pkg04State06.mono_changes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.mono_changes

/-- info: 'SvelteReactivity.Pkg04State06.getS_exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.getS_exec

/-- info: 'SvelteReactivity.Pkg04State06.getVar_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.getVar_run

/-- info: 'SvelteReactivity.Pkg04State06.ReadsVar.exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.ReadsVar.exec

/-- info: 'SvelteReactivity.Pkg04State06.readB_reads' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.readB_reads

/-- info: 'SvelteReactivity.Pkg04State06.var_reads' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.var_reads

/-- info: 'SvelteReactivity.Pkg04State06.passing_value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.passing_value

/-- info: 'SvelteReactivity.Pkg04State06.param_fixed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.param_fixed

/-- info: 'SvelteReactivity.Pkg04State06.passing_proxy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.passing_proxy

/-- info: 'SvelteReactivity.Pkg04State06.fn_getter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.fn_getter

/-- info: 'SvelteReactivity.Pkg04State06.member_getter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.member_getter

/-- info: 'SvelteReactivity.Pkg04State06.val_written' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.val_written

/-- info: 'SvelteReactivity.Pkg04State06.srcOf_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.srcOf_append

/-- info: 'SvelteReactivity.Pkg04State06.addSrc_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.addSrc_at

/-- info: 'SvelteReactivity.Pkg04State06.createProp_ret' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.createProp_ret

/-- info: 'SvelteReactivity.Pkg04State06.proxifyO_ret' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.proxifyO_ret

/-- info: 'SvelteReactivity.Pkg04State06.initial_ret' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.initial_ret

/-- info: 'SvelteReactivity.Pkg04State06.prop_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.prop_read

/-- info: 'SvelteReactivity.Pkg04State06.mem_map_sigs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.mem_map_sigs

/-- info: 'SvelteReactivity.Pkg04State06.reaction_depends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.reaction_depends

/-- info: 'SvelteReactivity.Pkg04State06.tracked_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.tracked_old

/-- info: 'SvelteReactivity.Pkg04State06.accessor_depends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.accessor_depends

/-- info: 'SvelteReactivity.Pkg04State06.cell_depends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.cell_depends

/-- info: 'SvelteReactivity.Pkg04State06.Sources.of_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Sources.of_wf

/-- info: 'SvelteReactivity.Pkg04State06.reaches_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.reaches_src

/-- info: 'SvelteReactivity.Pkg04State06.property_depends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.property_depends

/-- info: 'SvelteReactivity.Pkg04State06.conv_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.conv_changes

/-- info: 'SvelteReactivity.Pkg04State06.setVarX_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setVarX_changes

/-- info: 'SvelteReactivity.Pkg04State06.setVal_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setVal_changes

/-- info: 'SvelteReactivity.Pkg04State06.handler_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.handler_reruns

/-- info: 'SvelteReactivity.Pkg04State06.handler_may' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.handler_may

/-- info: 'SvelteReactivity.Pkg04State06.accessor_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.accessor_reruns

/-- info: 'SvelteReactivity.Pkg04State06.property_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.property_reruns

/-- info: 'SvelteReactivity.Pkg04State06.Stays.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stays.refl

/-- info: 'SvelteReactivity.Pkg04State06.Stays.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stays.trans

/-- info: 'SvelteReactivity.Pkg04State06.initOf_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.initOf_append

/-- info: 'SvelteReactivity.Pkg04State06.srcOf_append_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.srcOf_append_some

/-- info: 'SvelteReactivity.Pkg04State06.StaysAt.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.StaysAt.bind

/-- info: 'SvelteReactivity.Pkg04State06.StaysAt.newSrc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.StaysAt.newSrc

/-- info: 'SvelteReactivity.Pkg04State06.StaysAt.addSource' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.StaysAt.addSource

/-- info: 'SvelteReactivity.Pkg04State06.StaysAt.createProp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.StaysAt.createProp

/-- info: 'SvelteReactivity.Pkg04State06.StaysAt.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.StaysAt.append

/-- info: 'SvelteReactivity.Pkg04State06.StaysAt.mkProxyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.StaysAt.mkProxyO

/-- info: 'SvelteReactivity.Pkg04State06.StaysAt.proxifyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.StaysAt.proxifyO

/-- info: 'SvelteReactivity.Pkg04State06.prm_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.prm_stays

/-- info: 'SvelteReactivity.Pkg04State06.changes_or_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.changes_or_same

/-- info: 'SvelteReactivity.Pkg04State06.Old.stays' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Old.stays

/-- info: 'SvelteReactivity.Pkg04State06.Old.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Old.of

/-- info: 'SvelteReactivity.Pkg04State06.Done.split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Done.split

/-- info: 'SvelteReactivity.Pkg04State06.Old.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Old.bind

/-- info: 'SvelteReactivity.Pkg04State06.Old.setS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Old.setS

/-- info: 'SvelteReactivity.Pkg04State06.delVal_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.delVal_changes

/-- info: 'SvelteReactivity.Pkg04State06.truncate_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.truncate_changes

/-- info: 'SvelteReactivity.Pkg04State06.pset_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.pset_length

/-- info: 'SvelteReactivity.Pkg04State06.length_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.length_changes

/-- info: 'SvelteReactivity.Pkg04State06.length_removes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.length_removes

/-- info: 'SvelteReactivity.Pkg04State06.vGet_source' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.vGet_source

/-- info: 'SvelteReactivity.Pkg04State06.Lengths.old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Lengths.old

/-- info: 'SvelteReactivity.Pkg04State06.push_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.push_changes

/-- info: 'SvelteReactivity.Pkg04State06.push_index_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.push_index_changes

/-- info: 'SvelteReactivity.Pkg04State06.delete_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.delete_reruns

/-- info: 'SvelteReactivity.Pkg04State06.length_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.length_reruns

/-- info: 'SvelteReactivity.Pkg04State06.push_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.push_reruns

/-- info: 'SvelteReactivity.Pkg04State06.notUnsafe_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.notUnsafe_bind

/-- info: 'SvelteReactivity.Pkg04State06.runs_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.runs_same

/-- info: 'SvelteReactivity.Pkg04State06.quiet_exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.quiet_exec

/-- info: 'SvelteReactivity.Pkg04State06.quiet_toJs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.quiet_toJs

/-- info: 'SvelteReactivity.Pkg04State06.quiet_writeB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.quiet_writeB

/-- info: 'SvelteReactivity.Pkg04State06.write_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.write_ok

/-- info: 'SvelteReactivity.Pkg04State06.effect_write_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.effect_write_ok

/-- info: 'SvelteReactivity.Pkg04State06.handler_write_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.handler_write_ok

/-- info: 'SvelteReactivity.Pkg04State06.untrack_write_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.untrack_write_ok

/-- info: 'SvelteReactivity.Pkg04State06.setBy_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setBy_stays

/-- info: 'SvelteReactivity.Pkg04State06.execEff_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.execEff_stays

/-- info: 'SvelteReactivity.Pkg04State06.execEff_marks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.execEff_marks

/-- info: 'SvelteReactivity.Pkg04State06.scheduleEffect_status_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.scheduleEffect_status_ne

/-- info: 'SvelteReactivity.Pkg04State06.selfInval_status_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.selfInval_status_ne

/-- info: 'SvelteReactivity.Pkg04State06.runEff_status_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.runEff_status_ne

/-- info: 'SvelteReactivity.Pkg04State06.effect_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.effect_reruns

/-- info: 'SvelteReactivity.Pkg04State06.MayRun.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.MayRun.same

/-- info: 'SvelteReactivity.Pkg04State06.mayRun_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.mayRun_effect

/-- info: 'SvelteReactivity.Pkg04State06.asg_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.asg_changes

/-- info: 'SvelteReactivity.Pkg04State06.prop_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.prop_changes

/-- info: 'SvelteReactivity.Pkg04State06.delete_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.delete_changes

/-- info: 'SvelteReactivity.Pkg04State06.length_assign_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.length_assign_changes

/-- info: 'SvelteReactivity.Pkg04State06.push_call_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.push_call_changes

/-- info: 'SvelteReactivity.Pkg04State06.calm_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.calm_bind

/-- info: 'SvelteReactivity.Pkg04State06.calm_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.calm_total

/-- info: 'SvelteReactivity.Pkg04State06.stp_calm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.stp_calm

/-- info: 'SvelteReactivity.Pkg04State06.Stp.pure'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stp.pure'

/-- info: 'SvelteReactivity.Pkg04State06.Stp.bumpVersion' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stp.bumpVersion

/-- info: 'SvelteReactivity.Pkg04State06.Stp.extendLen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stp.extendLen

/-- info: 'SvelteReactivity.Pkg04State06.Stp.tGet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stp.tGet

/-- info: 'SvelteReactivity.Pkg04State06.Stp.initial' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stp.initial

/-- info: 'SvelteReactivity.Pkg04State06.Stp.pget' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stp.pget

/-- info: 'SvelteReactivity.Pkg04State06.Stp.vGet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stp.vGet

/-- info: 'SvelteReactivity.Pkg04State06.Stp.toLen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stp.toLen

/-- info: 'SvelteReactivity.Pkg04State06.Stp.truncOne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stp.truncOne

/-- info: 'SvelteReactivity.Pkg04State06.Stp.truncate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stp.truncate

/-- info: 'SvelteReactivity.Pkg04State06.Stp.psetTail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stp.psetTail

/-- info: 'SvelteReactivity.Pkg04State06.Stp.callSetter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stp.callSetter

/-- info: 'SvelteReactivity.Pkg04State06.Stp.psetHit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Stp.psetHit

/-- info: 'SvelteReactivity.Pkg04State06.IsMine.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.IsMine.of

/-- info: 'SvelteReactivity.Pkg04State06.IsMine.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.IsMine.same

/-- info: 'SvelteReactivity.Pkg04State06.check_skip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.check_skip

/-- info: 'SvelteReactivity.Pkg04State06.calm_seq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.calm_seq

/-- info: 'SvelteReactivity.Pkg04State06.pset_mine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.pset_mine

/-- info: 'SvelteReactivity.Pkg04State06.psetX_mine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.psetX_mine

/-- info: 'SvelteReactivity.Pkg04State06.setVal_mine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setVal_mine

/-- info: 'SvelteReactivity.Pkg04State06.delVal_mine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.delVal_mine

/-- info: 'SvelteReactivity.Pkg04State06.pushVal_mine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.pushVal_mine

/-- info: 'SvelteReactivity.Pkg04State06.setVarX_mine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setVarX_mine

/-- info: 'SvelteReactivity.Pkg04State06.calm_exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.calm_exec

/-- info: 'SvelteReactivity.Pkg04State06.mine_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.mine_ok

/-- info: 'SvelteReactivity.Pkg04State06.local_write_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.local_write_ok

/-- info: 'SvelteReactivity.Pkg04State06.Sim.at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Sim.at

/-- info: 'SvelteReactivity.Pkg04State06.Sim.len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Sim.len

/-- info: 'SvelteReactivity.Pkg04State06.Sim.cur' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Sim.cur

/-- info: 'SvelteReactivity.Pkg04State06.Sim.ownAs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Sim.ownAs

/-- info: 'SvelteReactivity.Pkg04State06.setsOnly_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setsOnly_append

/-- info: 'SvelteReactivity.Pkg04State06.RAt.ret' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.RAt.ret

/-- info: 'SvelteReactivity.Pkg04State06.RAt.err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.RAt.err

/-- info: 'SvelteReactivity.Pkg04State06.RAt.bind'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.RAt.bind'

/-- info: 'SvelteReactivity.Pkg04State06.RAt.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.RAt.bind

/-- info: 'SvelteReactivity.Pkg04State06.Same.pure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Same.pure

/-- info: 'SvelteReactivity.Pkg04State06.Same.throw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Same.throw

/-- info: 'SvelteReactivity.Pkg04State06.Same.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Same.bind

/-- info: 'SvelteReactivity.Pkg04State06.Same.getH' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Same.getH

/-- info: 'SvelteReactivity.Pkg04State06.map_lset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.map_lset

/-- info: 'SvelteReactivity.Pkg04State06.getS_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.getS_sim

/-- info: 'SvelteReactivity.Pkg04State06.peekS_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.peekS_sim

/-- info: 'SvelteReactivity.Pkg04State06.setS_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setS_sim

/-- info: 'SvelteReactivity.Pkg04State06.setSrc_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setSrc_sim

/-- info: 'SvelteReactivity.Pkg04State06.check_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.check_sim

/-- info: 'SvelteReactivity.Pkg04State06.newSrc_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.newSrc_sim

/-- info: 'SvelteReactivity.Pkg04State06.addSource_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.addSource_sim

/-- info: 'SvelteReactivity.Pkg04State06.createProp_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.createProp_sim

/-- info: 'SvelteReactivity.Pkg04State06.mkProxyO_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.mkProxyO_sim

/-- info: 'SvelteReactivity.Pkg04State06.proxifyO_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.proxifyO_sim

/-- info: 'SvelteReactivity.Pkg04State06.inReaction_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.inReaction_sim

/-- info: 'SvelteReactivity.Pkg04State06.proxify_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.proxify_sim

/-- info: 'SvelteReactivity.Pkg04State06.objs_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.objs_sim

/-- info: 'SvelteReactivity.Pkg04State06.objSet_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.objSet_sim

/-- info: 'SvelteReactivity.Pkg04State06.objDel_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.objDel_sim

/-- info: 'SvelteReactivity.Pkg04State06.alloc_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.alloc_sim

/-- info: 'SvelteReactivity.Pkg04State06.print_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.print_sim

/-- info: 'SvelteReactivity.Pkg04State06.bumpVersion_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.bumpVersion_sim

/-- info: 'SvelteReactivity.Pkg04State06.extendLen_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.extendLen_sim

/-- info: 'SvelteReactivity.Pkg04State06.grow_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.grow_sim

/-- info: 'SvelteReactivity.Pkg04State06.truncOne_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.truncOne_sim

/-- info: 'SvelteReactivity.Pkg04State06.truncate_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.truncate_sim

/-- info: 'SvelteReactivity.Pkg04State06.tGet_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.tGet_sim

/-- info: 'SvelteReactivity.Pkg04State06.initial_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.initial_sim

/-- info: 'SvelteReactivity.Pkg04State06.pget_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.pget_sim

/-- info: 'SvelteReactivity.Pkg04State06.vGet_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.vGet_sim

/-- info: 'SvelteReactivity.Pkg04State06.toLen_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.toLen_sim

/-- info: 'SvelteReactivity.Pkg04State06.callSetter_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.callSetter_sim

/-- info: 'SvelteReactivity.Pkg04State06.psetTail_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.psetTail_sim

/-- info: 'SvelteReactivity.Pkg04State06.pset_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.pset_sim

/-- info: 'SvelteReactivity.Pkg04State06.psetX_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.psetX_sim

/-- info: 'SvelteReactivity.Pkg04State06.setVal_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setVal_sim

/-- info: 'SvelteReactivity.Pkg04State06.pdelete_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.pdelete_sim

/-- info: 'SvelteReactivity.Pkg04State06.delVal_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.delVal_sim

/-- info: 'SvelteReactivity.Pkg04State06.pushVal_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.pushVal_sim

/-- info: 'SvelteReactivity.Pkg04State06.getVar_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.getVar_sim

/-- info: 'SvelteReactivity.Pkg04State06.conv_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.conv_sim

/-- info: 'SvelteReactivity.Pkg04State06.setVarX_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.setVarX_sim

/-- info: 'SvelteReactivity.Pkg04State06.stateVar_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.stateVar_sim

/-- info: 'SvelteReactivity.Pkg04State06.untrack_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.untrack_sim

/-- info: 'SvelteReactivity.Pkg04State06.attempt_sim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.attempt_sim

/-- info: 'SvelteReactivity.Pkg04State06.Sim.begin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Sim.begin

/-- info: 'SvelteReactivity.Pkg04State06.inRun_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.inRun_sim

/-- info: 'SvelteReactivity.Pkg04State06.lg_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.lg_sim

/-- info: 'SvelteReactivity.Pkg04State06.evalT_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.evalT_sim

/-- info: 'SvelteReactivity.Pkg04State06.evalDs_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.evalDs_sim

/-- info: 'SvelteReactivity.Pkg04State06.sim_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.sim_start

/-- info: 'SvelteReactivity.Pkg04State06.module_as_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.module_as_component

/-- info: 'SvelteReactivity.Pkg04State06.later_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.later_runs

/-- info: 'SvelteReactivity.Pkg04State06.later_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.later_handlers

/-- info: 'SvelteReactivity.Pkg04State06.Examples.envOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.envOp

/-- info: 'SvelteReactivity.Pkg04State06.Examples.envOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.envOwn

/-- info: 'SvelteReactivity.Pkg04State06.Examples.envQuiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.envQuiet

/-- info: 'SvelteReactivity.Pkg04State06.Examples.envSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.envSrc

/-- info: 'SvelteReactivity.Pkg04State06.Examples.envSame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.envSame

/-- info: 'SvelteReactivity.Pkg04State06.Examples.envCalm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.envCalm

/-- info: 'SvelteReactivity.Pkg04State06.Examples.envStays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.envStays

/-- info: 'SvelteReactivity.Pkg04State06.Examples.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.lengths

/-- info: 'SvelteReactivity.Pkg04State06.Examples.envPlain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.envPlain

/-- info: 'SvelteReactivity.Pkg04State06.Examples.prx_h' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.prx_h

/-- info: 'SvelteReactivity.Pkg04State06.Examples.versions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.versions

/-- info: 'SvelteReactivity.Pkg04State06.Examples.sources' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.sources

/-- info: 'SvelteReactivity.Pkg04State06.Examples.reaches_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.reaches_var

/-- info: 'SvelteReactivity.Pkg04State06.Examples.foreign_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.foreign_prop

/-- info: 'SvelteReactivity.Pkg04State06.Examples.reaches_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.reaches_effect

/-- info: 'SvelteReactivity.Pkg04State06.Examples.own_typed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.own_typed

/-- info: 'SvelteReactivity.Pkg04State06.Examples.values' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.values

/-- info: 'SvelteReactivity.Pkg04State06.Examples.fresh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.fresh

/-- info: 'SvelteReactivity.Pkg04State06.Examples.reaches_mine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.reaches_mine

/-- info: 'SvelteReactivity.Pkg04State06.Examples.acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.acyclic

/-- info: 'SvelteReactivity.Pkg04State06.Examples.std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.std

/-- info: 'SvelteReactivity.Pkg04State06.Examples.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State06.Examples.reachable
