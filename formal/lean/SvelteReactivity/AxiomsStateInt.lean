/-
  Axiom audit of the internal methods of the state extension (sec-annex-d-lean-state-int): every
  theorem of StateIntWF, StateIntReach, StateIntMut, StateIntClone, StateIntQuiet, StateIntRunes,
  StateIntEager and StateIntDev depends on the standard axioms only (`propext`,
  `Classical.choice`, `Quot.sound`), or on none.
  Clause references: sec-annex-d-lean-state-int, sec-annex-d-lean-checking.
-/
import SvelteReactivity.StateIntReach
import SvelteReactivity.StateIntEager
import SvelteReactivity.StateIntDev

/-- info: 'SvelteReactivity.StateExt.M.pureStd_app' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.M.pureStd_app

/-- info: 'SvelteReactivity.StateExt.Prg.All.exec' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Prg.All.exec

/-- info: 'SvelteReactivity.StateExt.Good.app' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.app

/-- info: 'SvelteReactivity.StateExt.Good.bindR' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.bindR

/-- info: 'SvelteReactivity.StateExt.Good.bindR'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.bindR'

/-- info: 'SvelteReactivity.StateExt.Good.keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.keep

/-- info: 'SvelteReactivity.StateExt.good_checkMutation' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_checkMutation

/-- info: 'SvelteReactivity.StateExt.good_createProp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_createProp

/-- info: 'SvelteReactivity.StateExt.good_proxifyO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_proxifyO

/-- info: 'SvelteReactivity.StateExt.good_proxify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_proxify

/-- info: 'SvelteReactivity.StateExt.good_bumpVersion' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_bumpVersion

/-- info: 'SvelteReactivity.StateExt.good_extendLen' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_extendLen

/-- info: 'SvelteReactivity.StateExt.good_tGet' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_tGet

/-- info: 'SvelteReactivity.StateExt.good_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_initial

/-- info: 'SvelteReactivity.StateExt.good_pget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_pget

/-- info: 'SvelteReactivity.StateExt.good_toLen' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_toLen

/-- info: 'SvelteReactivity.StateExt.good_truncOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_truncOne

/-- info: 'SvelteReactivity.StateExt.good_truncate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_truncate

/-- info: 'SvelteReactivity.StateExt.good_psetTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_psetTail

/-- info: 'SvelteReactivity.StateExt.good_pset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_pset

/-- info: 'SvelteReactivity.StateExt.good_proxySet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_proxySet

/-- info: 'SvelteReactivity.StateExt.good_phas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_phas

/-- info: 'SvelteReactivity.StateExt.good_pgop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_pgop

/-- info: 'SvelteReactivity.StateExt.good_pdefine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_pdefine

/-- info: 'SvelteReactivity.StateExt.good_pdelete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_pdelete

/-- info: 'SvelteReactivity.StateExt.good_presentKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_presentKeys

/-- info: 'SvelteReactivity.StateExt.good_addedKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_addedKeys

/-- info: 'SvelteReactivity.StateExt.good_pownKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_pownKeys

/-- info: 'SvelteReactivity.StateExt.good_psetProto' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_psetProto

/-- info: 'SvelteReactivity.StateExt.good_vGet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_vGet

/-- info: 'SvelteReactivity.StateExt.good_vHas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_vHas

/-- info: 'SvelteReactivity.StateExt.good_vSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_vSet

/-- info: 'SvelteReactivity.StateExt.good_vDelete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_vDelete

/-- info: 'SvelteReactivity.StateExt.good_vOwnKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_vOwnKeys

/-- info: 'SvelteReactivity.StateExt.good_vGop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_vGop

/-- info: 'SvelteReactivity.StateExt.good_vKeys_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_vKeys_go

/-- info: 'SvelteReactivity.StateExt.good_vKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_vKeys

/-- info: 'SvelteReactivity.StateExt.good_stateVar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_stateVar

/-- info: 'SvelteReactivity.StateExt.good_setVar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_setVar

/-- info: 'SvelteReactivity.StateExt.good_getVar' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_getVar

/-- info: 'SvelteReactivity.StateExt.good_untrack' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_untrack

/-- info: 'SvelteReactivity.StateExt.kindOf_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.kindOf_append

/-- info: 'SvelteReactivity.StateExt.good_allocObj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_allocObj

/-- info: 'SvelteReactivity.StateExt.kindOf_fillObj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.kindOf_fillObj

/-- info: 'SvelteReactivity.StateExt.good_fillObj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_fillObj

/-- info: 'SvelteReactivity.StateExt.good_warn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_warn

/-- info: 'SvelteReactivity.StateExt.good_cloneIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_cloneIdx

/-- info: 'SvelteReactivity.StateExt.good_cloneKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_cloneKeys

/-- info: 'SvelteReactivity.StateExt.good_clone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_clone

/-- info: 'SvelteReactivity.StateExt.good_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.good_snapshot

/-- info: 'SvelteReactivity.StateExt.TD.SrcOkT.congr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.SrcOkT.congr

/-- info: 'SvelteReactivity.StateExt.TD.runTd_td' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.runTd_td

/-- info: 'SvelteReactivity.StateExt.TD.ok_runTd_clear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_runTd_clear

/-- info: 'SvelteReactivity.StateExt.TD.ok_runTeardown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_runTeardown

/-- info: 'SvelteReactivity.StateExt.TD.ok_runEff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_runEff

/-- info: 'SvelteReactivity.StateExt.TD.ok_destroyTail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_destroyTail

/-- info: 'SvelteReactivity.StateExt.TD.ok_destroy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_destroy

/-- info: 'SvelteReactivity.StateExt.TD.ok_destroyKids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_destroyKids

/-- info: 'SvelteReactivity.StateExt.TD.ok_fresh' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_fresh

/-- info: 'SvelteReactivity.StateExt.TD.ok_runBody' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_runBody

/-- info: 'SvelteReactivity.StateExt.TD.ok_boundaryUp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_boundaryUp

/-- info: 'SvelteReactivity.StateExt.TD.ok_invokeBoundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_invokeBoundary

/-- info: 'SvelteReactivity.StateExt.TD.ok_handleError' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_handleError

/-- info: 'SvelteReactivity.StateExt.TD.ok_runEffect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_runEffect

/-- info: 'SvelteReactivity.StateExt.TD.ok_visit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_visit

/-- info: 'SvelteReactivity.StateExt.TD.ok_visits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_visits

/-- info: 'SvelteReactivity.StateExt.TD.ok_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_step

/-- info: 'SvelteReactivity.StateExt.TD.ok_flushOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_flushOk

/-- info: 'SvelteReactivity.StateExt.TD.ok_flushDepth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_flushDepth

/-- info: 'SvelteReactivity.StateExt.TD.ok_flushError' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_flushError

/-- info: 'SvelteReactivity.StateExt.TD.ok_destroyTop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_destroyTop

/-- info: 'SvelteReactivity.StateExt.TD.ok_createTop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_createTop

/-- info: 'SvelteReactivity.StateExt.TD.ok_pause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_pause

/-- info: 'SvelteReactivity.StateExt.TD.ok_resumeRec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_resumeRec

/-- info: 'SvelteReactivity.StateExt.TD.ok_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_resume

/-- info: 'SvelteReactivity.StateExt.TD.ok_suspend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_suspend

/-- info: 'SvelteReactivity.StateExt.TD.ok_resumeOwned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.ok_resumeOwned

/-- info: 'SvelteReactivity.StateExt.TD.cellOk_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.cellOk_finish

/-- info: 'SvelteReactivity.StateExt.TD.body_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.body_ok

/-- info: 'SvelteReactivity.StateExt.TD.cellOk_runEff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.cellOk_runEff

/-- info: 'SvelteReactivity.StateExt.TD.cellOk_runTd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.cellOk_runTd

/-- info: 'SvelteReactivity.StateExt.TD.cellOk_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.cellOk_top

/-- info: 'SvelteReactivity.StateExt.TD.treach_sreach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.treach_sreach

/-- info: 'SvelteReactivity.StateExt.TD.treach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.treach_inv

/-- info: 'SvelteReactivity.StateExt.TD.trun_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.trun_ok

/-- info: 'SvelteReactivity.StateExt.TD.treact_missing_dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.TD.treact_missing_dep

/-- info: 'SvelteReactivity.StateExt.SameRun.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.SameRun.refl

/-- info: 'SvelteReactivity.StateExt.SameRun.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.SameRun.trans

/-- info: 'SvelteReactivity.StateExt.Keeps.app' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Keeps.app

/-- info: 'SvelteReactivity.StateExt.Keeps.pure' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Keeps.pure

/-- info: 'SvelteReactivity.StateExt.Keeps.pure'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Keeps.pure'

/-- info: 'SvelteReactivity.StateExt.Keeps.throw' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Keeps.throw

/-- info: 'SvelteReactivity.StateExt.Keeps.getH' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Keeps.getH

/-- info: 'SvelteReactivity.StateExt.Keeps.getS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Keeps.getS

/-- info: 'SvelteReactivity.StateExt.Keeps.peekS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Keeps.peekS

/-- info: 'SvelteReactivity.StateExt.Keeps.setS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Keeps.setS

/-- info: 'SvelteReactivity.StateExt.Keeps.newSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Keeps.newSrc

/-- info: 'SvelteReactivity.StateExt.Keeps.bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Keeps.bind

/-- info: 'SvelteReactivity.StateExt.Keeps.bindR' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Keeps.bindR

/-- info: 'SvelteReactivity.StateExt.Keeps.bindR'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Keeps.bindR'

/-- info: 'SvelteReactivity.StateExt.Keeps.keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Keeps.keep

/-- info: 'SvelteReactivity.StateExt.keeps_addSource' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_addSource

/-- info: 'SvelteReactivity.StateExt.keeps_createProp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_createProp

/-- info: 'SvelteReactivity.StateExt.keeps_checkMutation' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_checkMutation

/-- info: 'SvelteReactivity.StateExt.keeps_mkProxyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_mkProxyO

/-- info: 'SvelteReactivity.StateExt.keeps_proxifyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_proxifyO

/-- info: 'SvelteReactivity.StateExt.keeps_proxify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_proxify

/-- info: 'SvelteReactivity.StateExt.keeps_bumpVersion' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_bumpVersion

/-- info: 'SvelteReactivity.StateExt.keeps_extendLen' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_extendLen

/-- info: 'SvelteReactivity.StateExt.keeps_tGet' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_tGet

/-- info: 'SvelteReactivity.StateExt.keeps_initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_initial

/-- info: 'SvelteReactivity.StateExt.keeps_pget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_pget

/-- info: 'SvelteReactivity.StateExt.keeps_toLen' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_toLen

/-- info: 'SvelteReactivity.StateExt.keeps_truncOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_truncOne

/-- info: 'SvelteReactivity.StateExt.keeps_truncate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_truncate

/-- info: 'SvelteReactivity.StateExt.keeps_psetTail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_psetTail

/-- info: 'SvelteReactivity.StateExt.keeps_pset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_pset

/-- info: 'SvelteReactivity.StateExt.keeps_proxySet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_proxySet

/-- info: 'SvelteReactivity.StateExt.keeps_phas' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_phas

/-- info: 'SvelteReactivity.StateExt.keeps_pgop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_pgop

/-- info: 'SvelteReactivity.StateExt.keeps_pdefine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_pdefine

/-- info: 'SvelteReactivity.StateExt.keeps_pdelete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_pdelete

/-- info: 'SvelteReactivity.StateExt.keeps_presentKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_presentKeys

/-- info: 'SvelteReactivity.StateExt.keeps_addedKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_addedKeys

/-- info: 'SvelteReactivity.StateExt.keeps_pownKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_pownKeys

/-- info: 'SvelteReactivity.StateExt.keeps_vGet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_vGet

/-- info: 'SvelteReactivity.StateExt.keeps_vHas' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_vHas

/-- info: 'SvelteReactivity.StateExt.keeps_vSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_vSet

/-- info: 'SvelteReactivity.StateExt.keeps_vDelete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_vDelete

/-- info: 'SvelteReactivity.StateExt.keeps_vOwnKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_vOwnKeys

/-- info: 'SvelteReactivity.StateExt.keeps_vGop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_vGop

/-- info: 'SvelteReactivity.StateExt.keeps_vKeys_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_vKeys_go

/-- info: 'SvelteReactivity.StateExt.keeps_vKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_vKeys

/-- info: 'SvelteReactivity.StateExt.keeps_stateVar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_stateVar

/-- info: 'SvelteReactivity.StateExt.keeps_setVar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_setVar

/-- info: 'SvelteReactivity.StateExt.keeps_untrack' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_untrack

/-- info: 'SvelteReactivity.StateExt.keeps_allocObj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_allocObj

/-- info: 'SvelteReactivity.StateExt.keeps_fillObj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_fillObj

/-- info: 'SvelteReactivity.StateExt.keeps_warn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_warn

/-- info: 'SvelteReactivity.StateExt.keeps_cloneIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_cloneIdx

/-- info: 'SvelteReactivity.StateExt.keeps_cloneKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_cloneKeys

/-- info: 'SvelteReactivity.StateExt.keeps_clone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_clone

/-- info: 'SvelteReactivity.StateExt.keeps_snapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.keeps_snapshot

/-- info: 'SvelteReactivity.StateExt.checkMutation_guarded' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.checkMutation_guarded

/-- info: 'SvelteReactivity.StateExt.unsafe_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.unsafe_set

/-- info: 'SvelteReactivity.StateExt.unsafe_delete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.unsafe_delete

/-- info: 'SvelteReactivity.StateExt.unsafe_define' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.unsafe_define

/-- info: 'SvelteReactivity.StateExt.unsafe_var' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.unsafe_var

/-- info: 'SvelteReactivity.StateExt.startRun_guarded' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.startRun_guarded

/-- info: 'SvelteReactivity.StateExt.guarded_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.guarded_same

/-- info: 'SvelteReactivity.StateExt.unsafe_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.unsafe_after

/-- info: 'SvelteReactivity.StateExt.proxify_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.proxify_owned

/-- info: 'SvelteReactivity.StateExt.local_proxy_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.local_proxy_ok

/-- info: 'SvelteReactivity.StateExt.local_var_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.local_var_ok

/-- info: 'SvelteReactivity.StateExt.untrack_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.untrack_write

/-- info: 'SvelteReactivity.StateExt.untrack_eager_unsafe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.untrack_eager_unsafe

/-- info: 'SvelteReactivity.StateExt.react_unsafe_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.react_unsafe_run

/-- info: 'SvelteReactivity.StateExt.Prg.NoSet.bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Prg.NoSet.bind

/-- info: 'SvelteReactivity.StateExt.Prg.NoSet.exec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Prg.NoSet.exec

/-- info: 'SvelteReactivity.StateExt.NoSet.app' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoSet.app

/-- info: 'SvelteReactivity.StateExt.NoSet.pure' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoSet.pure

/-- info: 'SvelteReactivity.StateExt.NoSet.pure'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoSet.pure'

/-- info: 'SvelteReactivity.StateExt.NoSet.throw' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoSet.throw

/-- info: 'SvelteReactivity.StateExt.NoSet.getH' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoSet.getH

/-- info: 'SvelteReactivity.StateExt.NoSet.getS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoSet.getS

/-- info: 'SvelteReactivity.StateExt.NoSet.peekS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoSet.peekS

/-- info: 'SvelteReactivity.StateExt.NoSet.newSrc' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoSet.newSrc

/-- info: 'SvelteReactivity.StateExt.NoSet.bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoSet.bind

/-- info: 'SvelteReactivity.StateExt.NoSet.bindR' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoSet.bindR

/-- info: 'SvelteReactivity.StateExt.NoSet.bindR'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoSet.bindR'

/-- info: 'SvelteReactivity.StateExt.noset_addSource' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_addSource

/-- info: 'SvelteReactivity.StateExt.noset_createProp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_createProp

/-- info: 'SvelteReactivity.StateExt.noset_mkProxyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_mkProxyO

/-- info: 'SvelteReactivity.StateExt.noset_proxifyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_proxifyO

/-- info: 'SvelteReactivity.StateExt.noset_proxify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_proxify

/-- info: 'SvelteReactivity.StateExt.noset_allocObj' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_allocObj

/-- info: 'SvelteReactivity.StateExt.noset_fillObj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_fillObj

/-- info: 'SvelteReactivity.StateExt.noset_warn' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_warn

/-- info: 'SvelteReactivity.StateExt.noset_tGet' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_tGet

/-- info: 'SvelteReactivity.StateExt.noset_initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_initial

/-- info: 'SvelteReactivity.StateExt.noset_pget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_pget

/-- info: 'SvelteReactivity.StateExt.noset_phas' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_phas

/-- info: 'SvelteReactivity.StateExt.noset_pgop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_pgop

/-- info: 'SvelteReactivity.StateExt.noset_presentKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_presentKeys

/-- info: 'SvelteReactivity.StateExt.noset_addedKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_addedKeys

/-- info: 'SvelteReactivity.StateExt.noset_pownKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_pownKeys

/-- info: 'SvelteReactivity.StateExt.noset_vGet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_vGet

/-- info: 'SvelteReactivity.StateExt.noset_vHas' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_vHas

/-- info: 'SvelteReactivity.StateExt.noset_vOwnKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_vOwnKeys

/-- info: 'SvelteReactivity.StateExt.noset_vGop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_vGop

/-- info: 'SvelteReactivity.StateExt.noset_vKeys_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_vKeys_go

/-- info: 'SvelteReactivity.StateExt.noset_vKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_vKeys

/-- info: 'SvelteReactivity.StateExt.noset_cloneIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_cloneIdx

/-- info: 'SvelteReactivity.StateExt.noset_cloneKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_cloneKeys

/-- info: 'SvelteReactivity.StateExt.noset_clone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_clone

/-- info: 'SvelteReactivity.StateExt.noset_snapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.noset_snapshot

/-- info: 'SvelteReactivity.StateExt.react_noset_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.react_noset_run

/-- info: 'SvelteReactivity.StateExt.cloneIdx_unc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.cloneIdx_unc

/-- info: 'SvelteReactivity.StateExt.cloneKeys_unc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.cloneKeys_unc

/-- info: 'SvelteReactivity.StateExt.all_bind_any' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.all_bind_any

/-- info: 'SvelteReactivity.StateExt.clone_unc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.clone_unc

/-- info: 'SvelteReactivity.StateExt.snapshot_warn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.snapshot_warn

/-- info: 'SvelteReactivity.StateExt.snapshot_date' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.snapshot_date

/-- info: 'SvelteReactivity.StateExt.snapshot_event_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.snapshot_event_target

/-- info: 'SvelteReactivity.StateExt.clone_tojson' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.clone_tojson

/-- info: 'SvelteReactivity.StateExt.snapshot_structured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.snapshot_structured

/-- info: 'SvelteReactivity.StateExt.Prg.noGet_bind_all' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Prg.noGet_bind_all

/-- info: 'SvelteReactivity.StateExt.Quiet.pure' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.pure

/-- info: 'SvelteReactivity.StateExt.Quiet.pure'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.pure'

/-- info: 'SvelteReactivity.StateExt.Quiet.throw' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.throw

/-- info: 'SvelteReactivity.StateExt.Quiet.getH' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.getH

/-- info: 'SvelteReactivity.StateExt.Quiet.getS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.getS

/-- info: 'SvelteReactivity.StateExt.Quiet.peekS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.peekS

/-- info: 'SvelteReactivity.StateExt.Quiet.setS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.setS

/-- info: 'SvelteReactivity.StateExt.Quiet.newSrc' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.newSrc

/-- info: 'SvelteReactivity.StateExt.Quiet.checkMutation' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.checkMutation

/-- info: 'SvelteReactivity.StateExt.Quiet.bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.bind

/-- info: 'SvelteReactivity.StateExt.Quiet.bind'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.bind'

/-- info: 'SvelteReactivity.StateExt.Quiet.ofKeeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.ofKeeps

/-- info: 'SvelteReactivity.StateExt.Quiet.untrack_noGet' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.untrack_noGet

/-- info: 'SvelteReactivity.StateExt.Quiet.untracked' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Quiet.untracked

/-- info: 'SvelteReactivity.StateExt.quiet_getVar' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.quiet_getVar

/-- info: 'SvelteReactivity.StateExt.quiet_addSource' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.quiet_addSource

/-- info: 'SvelteReactivity.StateExt.quiet_createProp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.quiet_createProp

/-- info: 'SvelteReactivity.StateExt.quiet_mkProxyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.quiet_mkProxyO

/-- info: 'SvelteReactivity.StateExt.quiet_proxifyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.quiet_proxifyO

/-- info: 'SvelteReactivity.StateExt.quiet_tGet' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.quiet_tGet

/-- info: 'SvelteReactivity.StateExt.quiet_initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.quiet_initial

/-- info: 'SvelteReactivity.StateExt.quiet_pget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.quiet_pget

/-- info: 'SvelteReactivity.StateExt.quiet_vGet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.quiet_vGet

/-- info: 'SvelteReactivity.StateExt.toProg_eval' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.toProg_eval

/-- info: 'SvelteReactivity.StateExt.toProg_below' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.toProg_below

/-- info: 'SvelteReactivity.StateExt.rder_below' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.rder_below

/-- info: 'SvelteReactivity.StateExt.derived_reads_proxy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.derived_reads_proxy

/-- info: 'SvelteReactivity.StateExt.derived_unsafe_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.derived_unsafe_value

/-- info: 'SvelteReactivity.StateExt.length_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.length_error

/-- info: 'SvelteReactivity.StateExt.length_range_nothing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.length_range_nothing

/-- info: 'SvelteReactivity.StateExt.trace_transparent' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.trace_transparent

/-- info: 'SvelteReactivity.StateExt.react_trace_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.react_trace_deps

/-- info: 'SvelteReactivity.StateExt.inspect_unsafe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.inspect_unsafe

/-- info: 'SvelteReactivity.StateExt.rest_hidden' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.rest_hidden

/-- info: 'SvelteReactivity.StateExt.rest_visible' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.rest_visible

/-- info: 'SvelteReactivity.StateExt.rest_keys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.rest_keys

/-- info: 'SvelteReactivity.StateExt.rest_set' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.rest_set

/-- info: 'SvelteReactivity.StateExt.xjEq_objects' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.xjEq_objects

/-- info: 'SvelteReactivity.StateExt.identity_change_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.identity_change_reruns

/-- info: 'SvelteReactivity.StateExt.module_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.module_shared

/-- info: 'SvelteReactivity.StateExt.split_last' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.split_last

/-- info: 'SvelteReactivity.StateExt.sid_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.sid_inj

/-- info: 'SvelteReactivity.StateExt.cid_ne_sid' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.cid_ne_sid

/-- info: 'SvelteReactivity.StateExt.invoke_quiet' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.invoke_quiet

/-- info: 'SvelteReactivity.StateExt.tracked_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.tracked_append

/-- info: 'SvelteReactivity.StateExt.inspectFn_tracked' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.inspectFn_tracked

/-- info: 'SvelteReactivity.StateExt.inspect_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.inspect_deps

/-- info: 'SvelteReactivity.StateExt.inspect_exception' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.inspect_exception

/-- info: 'SvelteReactivity.StateExt.selfInval_exc'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.selfInval_exc'

/-- info: 'SvelteReactivity.StateExt.inspect_exception_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.inspect_exception_run

/-- info: 'SvelteReactivity.StateExt.execEff_log' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.execEff_log

/-- info: 'SvelteReactivity.StateExt.selfInval_log'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.selfInval_log'

/-- info: 'SvelteReactivity.StateExt.runEff_log'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.runEff_log'

/-- info: 'SvelteReactivity.StateExt.eager_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.eager_unchanged

/-- info: 'SvelteReactivity.StateExt.inspect_update_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.inspect_update_sync

/-- info: 'SvelteReactivity.StateExt.idreach_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.idreach_inv

/-- info: 'SvelteReactivity.StateExt.id_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.id_prefix

/-- info: 'SvelteReactivity.StateExt.render_invalid_prefix' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.render_invalid_prefix

/-- info: 'SvelteReactivity.StateExt.own_mutation_exec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.own_mutation_exec

/-- info: 'SvelteReactivity.StateExt.own_mutation_warns' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.own_mutation_warns

/-- info: 'SvelteReactivity.StateExt.own_renamed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.own_renamed

/-- info: 'SvelteReactivity.StateExt.own_rest' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.own_rest

/-- info: 'SvelteReactivity.StateExt.own_bound' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.own_bound

/-- info: 'SvelteReactivity.StateExt.own_not_proxy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.own_not_proxy

/-- info: 'SvelteReactivity.StateExt.own_production' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.own_production

/-- info: 'SvelteReactivity.StateExt.own_production_exec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.own_production_exec

/-- info: 'SvelteReactivity.StateExt.own_binding_exec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.own_binding_exec

/-- info: 'SvelteReactivity.StateExt.dev_eq_value' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.dev_eq_value

/-- info: 'SvelteReactivity.StateExt.dev_eq_target' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.dev_eq_target

/-- info: 'SvelteReactivity.StateExt.dev_eq_plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.dev_eq_plain
