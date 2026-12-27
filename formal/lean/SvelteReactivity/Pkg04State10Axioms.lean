/-
  Annex D.1, package 04-state-10 (sec-state-fields-runtime-client): axiom audit of the theorems of
  `Pkg04State10*.lean`. Each `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The checks of
  `Pkg04State10Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg04State10Examples

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.pure

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.pure'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.pure'

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.throw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.throw

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.getH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.getH

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.getS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.getS

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.peekS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.peekS

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.setS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.setS

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.setSrc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.setSrc

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.newSrc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.newSrc

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.newVar' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.newVar

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.check

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.addSource' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.addSource

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.bind

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.createProp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.createProp

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.proxifyO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.proxifyO

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.proxify' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.proxify

/-- info: 'SvelteReactivity.Pkg04State10.ObjK.nested' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ObjK.nested

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.bumpVersion' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.bumpVersion

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.extendLen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.extendLen

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.tGet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.tGet

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.initial' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.initial

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.pget' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.pget

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.toLen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.toLen

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.truncOne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.truncOne

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.truncate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.truncate

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.psetTail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.psetTail

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.pset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.pset

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.callSetter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.callSetter

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.psetHit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.psetHit

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.psetX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.psetX

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.vGet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.vGet

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.getVar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.getVar

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.setVarX' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.setVarX

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.stateVar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.stateVar

/-- info: 'SvelteReactivity.Pkg04State10.EnvObj.proxySetX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.EnvObj.proxySetX

/-- info: 'SvelteReactivity.Pkg04State10.dec_enc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.dec_enc

/-- info: 'SvelteReactivity.Pkg04State10.dec_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.dec_plain

/-- info: 'SvelteReactivity.Pkg04State10.pk_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.pk_inj

/-- info: 'SvelteReactivity.Pkg04State10.pk_ne_slot' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.pk_ne_slot

/-- info: 'SvelteReactivity.Pkg04State10.slotKey_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.slotKey_inj

/-- info: 'SvelteReactivity.Pkg04State10.propOf_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.propOf_append

/-- info: 'SvelteReactivity.Pkg04State10.propOf_putKey' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.propOf_putKey

/-- info: 'SvelteReactivity.Pkg04State10.instAt_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.instAt_iff

/-- info: 'SvelteReactivity.Pkg04State10.slotOf_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.slotOf_eq

/-- info: 'SvelteReactivity.Pkg04State10.slotOf_inst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.slotOf_inst

/-- info: 'SvelteReactivity.Pkg04State10.recAt_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.recAt_congr

/-- info: 'SvelteReactivity.Pkg04State10.instAt_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.instAt_congr

/-- info: 'SvelteReactivity.Pkg04State10.slotOf_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.slotOf_congr

/-- info: 'SvelteReactivity.Pkg04State10.recAt_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.recAt_lt

/-- info: 'SvelteReactivity.Pkg04State10.recAt_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.recAt_push

/-- info: 'SvelteReactivity.Pkg04State10.setEls_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.setEls_run

/-- info: 'SvelteReactivity.Pkg04State10.Prog.NoHide.ordered' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.Prog.NoHide.ordered

/-- info: 'SvelteReactivity.Pkg04State10.Grow.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.Grow.refl

/-- info: 'SvelteReactivity.Pkg04State10.Grow.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.Grow.trans

/-- info: 'SvelteReactivity.Pkg04State10.Inv.congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.Inv.congr

/-- info: 'SvelteReactivity.Pkg04State10.Grow.congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.Grow.congr

/-- info: 'SvelteReactivity.Pkg04State10.keep_records' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.keep_records

/-- info: 'SvelteReactivity.Pkg04State10.SafeAt.pure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.SafeAt.pure

/-- info: 'SvelteReactivity.Pkg04State10.SafeAt.throw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.SafeAt.throw

/-- info: 'SvelteReactivity.Pkg04State10.SafeAt.lift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.SafeAt.lift

/-- info: 'SvelteReactivity.Pkg04State10.SafeAt.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.SafeAt.bind

/-- info: 'SvelteReactivity.Pkg04State10.SafeAt.objs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.SafeAt.objs

/-- info: 'SvelteReactivity.Pkg04State10.SafeAt.ret' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.SafeAt.ret

/-- info: 'SvelteReactivity.Pkg04State10.SafeAt.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.SafeAt.push

/-- info: 'SvelteReactivity.Pkg04State10.SafeAt.allocRec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.SafeAt.allocRec

/-- info: 'SvelteReactivity.Pkg04State10.SafeAt.allocObj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.SafeAt.allocObj

/-- info: 'SvelteReactivity.Pkg04State10.SafeAt.putOwn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.SafeAt.putOwn

/-- info: 'SvelteReactivity.Pkg04State10.safe_getField' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_getField

/-- info: 'SvelteReactivity.Pkg04State10.safe_setField' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_setField

/-- info: 'SvelteReactivity.Pkg04State10.safe_vGet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_vGet

/-- info: 'SvelteReactivity.Pkg04State10.safe_getPub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_getPub

/-- info: 'SvelteReactivity.Pkg04State10.safe_plainSet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_plainSet

/-- info: 'SvelteReactivity.Pkg04State10.safe_proxySetX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_proxySetX

/-- info: 'SvelteReactivity.Pkg04State10.safe_setPub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_setPub

/-- info: 'SvelteReactivity.Pkg04State10.safe_getRef' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_getRef

/-- info: 'SvelteReactivity.Pkg04State10.safe_setRef' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_setRef

/-- info: 'SvelteReactivity.Pkg04State10.safe_getG' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_getG

/-- info: 'SvelteReactivity.Pkg04State10.safe_setG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_setG

/-- info: 'SvelteReactivity.Pkg04State10.stateVar_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.stateVar_run

/-- info: 'SvelteReactivity.Pkg04State10.addSlot_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.addSlot_run

/-- info: 'SvelteReactivity.Pkg04State10.safe_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_state

/-- info: 'SvelteReactivity.Pkg04State10.safe_withInst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_withInst

/-- info: 'SvelteReactivity.Pkg04State10.safe_callVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_callVal

/-- info: 'SvelteReactivity.Pkg04State10.names_dec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.names_dec

/-- info: 'SvelteReactivity.Pkg04State10.evalF_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.evalF_safe

/-- info: 'SvelteReactivity.Pkg04State10.safe_elem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_elem

/-- info: 'SvelteReactivity.Pkg04State10.safe_elems' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.safe_elems

/-- info: 'SvelteReactivity.Pkg04State10.chain_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.chain_base

/-- info: 'SvelteReactivity.Pkg04State10.anc_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.anc_self

/-- info: 'SvelteReactivity.Pkg04State10.run_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.run_safe

/-- info: 'SvelteReactivity.Pkg04State10.eval_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.eval_safe

/-- info: 'SvelteReactivity.Pkg04State10.body_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.body_safe

/-- info: 'SvelteReactivity.Pkg04State10.Runs.good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.Runs.good

/-- info: 'SvelteReactivity.Pkg04State10.FieldAt.grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.FieldAt.grow

/-- info: 'SvelteReactivity.Pkg04State10.Good.fieldAt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.Good.fieldAt

/-- info: 'SvelteReactivity.Pkg04State10.getRef_field' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.getRef_field

/-- info: 'SvelteReactivity.Pkg04State10.setRef_field' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.setRef_field

/-- info: 'SvelteReactivity.Pkg04State10.getField_exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.getField_exec

/-- info: 'SvelteReactivity.Pkg04State10.setRef_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.setRef_exec

/-- info: 'SvelteReactivity.Pkg04State10.setRef_unsafe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.setRef_unsafe

/-- info: 'SvelteReactivity.Pkg04State10.read_exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.read_exec

/-- info: 'SvelteReactivity.Pkg04State10.assign_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.assign_exec

/-- info: 'SvelteReactivity.Pkg04State10.assignment_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.assignment_value

/-- info: 'SvelteReactivity.Pkg04State10.field_assignment_stores' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.field_assignment_stores

/-- info: 'SvelteReactivity.Pkg04State10.update_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.update_exec

/-- info: 'SvelteReactivity.Pkg04State10.logic_short' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.logic_short

/-- info: 'SvelteReactivity.Pkg04State10.logic_takes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.logic_takes

/-- info: 'SvelteReactivity.Pkg04State10.logic_takes_is_assignment' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.logic_takes_is_assignment

/-- info: 'SvelteReactivity.Pkg04State10.logic_short_derived' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.logic_short_derived

/-- info: 'SvelteReactivity.Pkg04State10.assign_derived_throws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.assign_derived_throws

/-- info: 'SvelteReactivity.Pkg04State10.field_write_elsewhere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.field_write_elsewhere

/-- info: 'SvelteReactivity.Pkg04State10.private_receiver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.private_receiver

/-- info: 'SvelteReactivity.Pkg04State10.public_private_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.public_private_distinct

/-- info: 'SvelteReactivity.Pkg04State10.mem_ownNames' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.mem_ownNames

/-- info: 'SvelteReactivity.Pkg04State10.ownPairs_names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.ownPairs_names

/-- info: 'SvelteReactivity.Pkg04State10.field_is_accessor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.field_is_accessor

/-- info: 'SvelteReactivity.Pkg04State10.in_and_own' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.in_and_own

/-- info: 'SvelteReactivity.Pkg04State10.enumeration' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.enumeration

/-- info: 'SvelteReactivity.Pkg04State10.field_declaration' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.field_declaration

/-- info: 'SvelteReactivity.Pkg04State10.elems_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.elems_fields

/-- info: 'SvelteReactivity.Pkg04State10.construct_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.construct_fields

/-- info: 'SvelteReactivity.Pkg04State10.new_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.new_fields

/-- info: 'SvelteReactivity.Pkg04State10.inherited_accessor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.inherited_accessor

/-- info: 'SvelteReactivity.Pkg04State10.method_this' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.method_this

/-- info: 'SvelteReactivity.Pkg04State10.detached_this' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.detached_this

/-- info: 'SvelteReactivity.Pkg04State10.arrow_this' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.arrow_this

/-- info: 'SvelteReactivity.Pkg04State10.arrow_created' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.arrow_created

/-- info: 'SvelteReactivity.Pkg04State10.arrow_field_this' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.arrow_field_this

/-- info: 'SvelteReactivity.Pkg04State10.Good.startRun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.Good.startRun

/-- info: 'SvelteReactivity.Pkg04State10.Good.endRun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.Good.endRun

/-- info: 'SvelteReactivity.Pkg04State10.cell_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.cell_finish

/-- info: 'SvelteReactivity.Pkg04State10.cell_runEff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.cell_runEff

/-- info: 'SvelteReactivity.Pkg04State10.cell_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.cell_top

/-- info: 'SvelteReactivity.Pkg04State10.freach_sreach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.freach_sreach

/-- info: 'SvelteReactivity.Pkg04State10.mem0_noInst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.mem0_noInst

/-- info: 'SvelteReactivity.Pkg04State10.mem0_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.mem0_inv

/-- info: 'SvelteReactivity.Pkg04State10.freach_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.freach_good

/-- info: 'SvelteReactivity.Pkg04State10.freach_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.freach_mem

/-- info: 'SvelteReactivity.Pkg04State10.Reaches.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.Reaches.mono

/-- info: 'SvelteReactivity.Pkg04State10.Reaches.good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.Reaches.good

/-- info: 'SvelteReactivity.Pkg04State10.act_of_changes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.act_of_changes

/-- info: 'SvelteReactivity.Pkg04State10.Assigns.good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.Assigns.good

/-- info: 'SvelteReactivity.Pkg04State10.Assigns.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.Assigns.mono

/-- info: 'SvelteReactivity.Pkg04State10.field_read_depends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.field_read_depends

/-- info: 'SvelteReactivity.Pkg04State10.field_write_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.field_write_reruns

/-- info: 'SvelteReactivity.Pkg04State10.field_write_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.field_write_quiet

/-- info: 'SvelteReactivity.Pkg04State10.run_init' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.run_init

/-- info: 'SvelteReactivity.Pkg04State10.bind_ok_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.bind_ok_inv

/-- info: 'SvelteReactivity.Pkg04State10.elem_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.elem_mono

/-- info: 'SvelteReactivity.Pkg04State10.elems_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.elems_mono

/-- info: 'SvelteReactivity.Pkg04State10.InitAt.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.InitAt.mono

/-- info: 'SvelteReactivity.Pkg04State10.SafeAt.good' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.SafeAt.good

/-- info: 'SvelteReactivity.Pkg04State10.superPart_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.superPart_safe

/-- info: 'SvelteReactivity.Pkg04State10.InitAt.good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.InitAt.good

/-- info: 'SvelteReactivity.Pkg04State10.run_new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.run_new

/-- info: 'SvelteReactivity.Pkg04State10.pushInst_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.pushInst_good

/-- info: 'SvelteReactivity.Pkg04State10.fields_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.fields_settled

/-- info: 'SvelteReactivity.Pkg04State10.derived_reads_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.derived_reads_fields

/-- info: 'SvelteReactivity.Pkg04State10.derived_reads_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.derived_reads_field

/-- info: 'SvelteReactivity.Pkg04State10.assigns_elsewhere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State10.assigns_elsewhere
