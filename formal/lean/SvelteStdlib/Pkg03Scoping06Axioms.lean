/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-06: the axioms of every theorem of
  Pkg03Scoping06*.lean (sec-annex-d-core-axioms). Only the standard axioms propext, Classical.choice and
  Quot.sound may appear.
-/
import SvelteStdlib.Pkg03Scoping06Examples

/-- info: 'SvelteStdlib.Pkg03Scoping06.dec_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.dec_enc

/-- info: 'SvelteStdlib.Pkg03Scoping06.enc_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.enc_inj

/-- info: 'SvelteStdlib.Pkg03Scoping06.enc_nullish' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.enc_nullish

/-- info: 'SvelteStdlib.Pkg03Scoping06.enc_object' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.enc_object

/-- info: 'SvelteStdlib.Pkg03Scoping06.enc_safeEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.enc_safeEq

/-- info: 'SvelteStdlib.Pkg03Scoping06.bind_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.bind_ok

/-- info: 'SvelteStdlib.Pkg03Scoping06.bind_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.bind_err

/-- info: 'SvelteStdlib.Pkg03Scoping06.of_bind_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.of_bind_ok

/-- info: 'SvelteStdlib.Pkg03Scoping06.pure_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.pure_eq

/-- info: 'SvelteStdlib.Pkg03Scoping06.Keeps.pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Keeps.pure

/-- info: 'SvelteStdlib.Pkg03Scoping06.Keeps.throw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Keeps.throw

/-- info: 'SvelteStdlib.Pkg03Scoping06.Keeps.lift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Keeps.lift

/-- info: 'SvelteStdlib.Pkg03Scoping06.Keeps.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Keeps.bind

/-- info: 'SvelteStdlib.Pkg03Scoping06.Keeps.ite' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Keeps.ite

/-- info: 'SvelteStdlib.Pkg03Scoping06.Stable.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Stable.mono

/-- info: 'SvelteStdlib.Pkg03Scoping06.Stable.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Stable.same

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_getKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_getKey

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_putKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_putKey

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_getPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_getPath

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_alloc

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_arrayOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_arrayOf

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_restObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_restObj

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_coercible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_coercible

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_collVal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_collVal

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_refVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_refVal

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_readSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_readSub

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_readBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_readBase

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_readPlace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_readPlace

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_readRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_readRoot

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_compute' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_compute

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_assignKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_assignKey

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_assignMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_assignMem

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_how' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_how

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_updHow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_updHow

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_setStore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_setStore

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_assignSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_assignSub

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_invalidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_invalidate

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_assignItem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_assignItem

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_writeVar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_writeVar

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_assignVar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_assignVar

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_assignBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_assignBase

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_bindSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_bindSet

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_assignProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_assignProp

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_assignTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_assignTo

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_logged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_logged

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_iterates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_iterates

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_loop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_loop

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_eval

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_assignPat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_assignPat

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_assignElems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_assignElems

/-- info: 'SvelteStdlib.Pkg03Scoping06.keeps_assignProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.keeps_assignProps

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_note' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_note

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_close

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_doAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_doAct

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_stable

/-- info: 'SvelteStdlib.Pkg03Scoping06.eval_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.eval_reach

/-- info: 'SvelteStdlib.Pkg03Scoping06.grow_doAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.grow_doAct

/-- info: 'SvelteStdlib.Pkg03Scoping06.grow_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.grow_stable

/-- info: 'SvelteStdlib.Pkg03Scoping06.eval_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.eval_grow

/-- info: 'SvelteStdlib.Pkg03Scoping06.eff_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.eff_stable

/-- info: 'SvelteStdlib.Pkg03Scoping06.eval_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.eval_eff

/-- info: 'SvelteStdlib.Pkg03Scoping06.fromStore_setOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.fromStore_setOf

/-- info: 'SvelteStdlib.Pkg03Scoping06.NoSet.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.NoSet.trans

/-- info: 'SvelteStdlib.Pkg03Scoping06.NoSet.log' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.NoSet.log

/-- info: 'SvelteStdlib.Pkg03Scoping06.noSet_note' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.noSet_note

/-- info: 'SvelteStdlib.Pkg03Scoping06.noSet_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.noSet_frame

/-- info: 'SvelteStdlib.Pkg03Scoping06.noSet_callUnsub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.noSet_callUnsub

/-- info: 'SvelteStdlib.Pkg03Scoping06.noSet_release' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.noSet_release

/-- info: 'SvelteStdlib.Pkg03Scoping06.noSet_subscribeTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.noSet_subscribeTo

/-- info: 'SvelteStdlib.Pkg03Scoping06.noSet_peek' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.noSet_peek

/-- info: 'SvelteStdlib.Pkg03Scoping06.noSet_reopen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.noSet_reopen

/-- info: 'SvelteStdlib.Pkg03Scoping06.noSet_storeGet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.noSet_storeGet

/-- info: 'SvelteStdlib.Pkg03Scoping06.calls_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.calls_stable

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignSub_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignSub_nil

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignSub_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignSub_cons

/-- info: 'SvelteStdlib.Pkg03Scoping06.compute_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.compute_eq

/-- info: 'SvelteStdlib.Pkg03Scoping06.compute_upd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.compute_upd

/-- info: 'SvelteStdlib.Pkg03Scoping06.setStore_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.setStore_obj

/-- info: 'SvelteStdlib.Pkg03Scoping06.invalidate_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.invalidate_some

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignKey_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignKey_eq

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignMem_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignMem_cons

/-- info: 'SvelteStdlib.Pkg03Scoping06.refVal_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.refVal_const

/-- info: 'SvelteStdlib.Pkg03Scoping06.refVal_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.refVal_sig

/-- info: 'SvelteStdlib.Pkg03Scoping06.refVal_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.refVal_var

/-- info: 'SvelteStdlib.Pkg03Scoping06.eval_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.eval_assign

/-- info: 'SvelteStdlib.Pkg03Scoping06.eval_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.eval_update

/-- info: 'SvelteStdlib.Pkg03Scoping06.callSet_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.callSet_calls

/-- info: 'SvelteStdlib.Pkg03Scoping06.setStore_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.setStore_sets

/-- info: 'SvelteStdlib.Pkg03Scoping06.Sets.pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Sets.pre

/-- info: 'SvelteStdlib.Pkg03Scoping06.Sets.value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Sets.value

/-- info: 'SvelteStdlib.Pkg03Scoping06.assign_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assign_store

/-- info: 'SvelteStdlib.Pkg03Scoping06.assign_store_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assign_store_throws

/-- info: 'SvelteStdlib.Pkg03Scoping06.refVal_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.refVal_calls

/-- info: 'SvelteStdlib.Pkg03Scoping06.readSub_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.readSub_calls

/-- info: 'SvelteStdlib.Pkg03Scoping06.act_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.act_store

/-- info: 'SvelteStdlib.Pkg03Scoping06.readSub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.readSub_eq

/-- info: 'SvelteStdlib.Pkg03Scoping06.read_after_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.read_after_sets

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignSub_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignSub_upd

/-- info: 'SvelteStdlib.Pkg03Scoping06.compound_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.compound_store

/-- info: 'SvelteStdlib.Pkg03Scoping06.compound_store_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.compound_store_throws

/-- info: 'SvelteStdlib.Pkg03Scoping06.logical_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.logical_store

/-- info: 'SvelteStdlib.Pkg03Scoping06.logical_store_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.logical_store_short

/-- info: 'SvelteStdlib.Pkg03Scoping06.update_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.update_store

/-- info: 'SvelteStdlib.Pkg03Scoping06.update_store_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.update_store_throws

/-- info: 'SvelteStdlib.Pkg03Scoping06.update_types' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.update_types

/-- info: 'SvelteStdlib.Pkg03Scoping06.lookup_setKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.lookup_setKey

/-- info: 'SvelteStdlib.Pkg03Scoping06.get_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.get_put

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignMem_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignMem_eq

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignMem_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignMem_keeps

/-- info: 'SvelteStdlib.Pkg03Scoping06.mutate_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.mutate_store

/-- info: 'SvelteStdlib.Pkg03Scoping06.mutate_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.mutate_same

/-- info: 'SvelteStdlib.Pkg03Scoping06.refVal_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.refVal_deps

/-- info: 'SvelteStdlib.Pkg03Scoping06.readSub_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.readSub_untracked

/-- info: 'SvelteStdlib.Pkg03Scoping06.setStore_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.setStore_deps

/-- info: 'SvelteStdlib.Pkg03Scoping06.mutate_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.mutate_untracked

/-- info: 'SvelteStdlib.Pkg03Scoping06.each_item_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.each_item_store

/-- info: 'SvelteStdlib.Pkg03Scoping06.bind_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.bind_store

/-- info: 'SvelteStdlib.Pkg03Scoping06.readSub_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.readSub_data

/-- info: 'SvelteStdlib.Pkg03Scoping06.bind_store_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.bind_store_member

/-- info: 'SvelteStdlib.Pkg03Scoping06.Sets.then' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Sets.then

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignProp_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignProp_nil

/-- info: 'SvelteStdlib.Pkg03Scoping06.bind_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.bind_component

/-- info: 'SvelteStdlib.Pkg03Scoping06.readPlace_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.readPlace_ok

/-- info: 'SvelteStdlib.Pkg03Scoping06.prop_mutate_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.prop_mutate_store

/-- info: 'SvelteStdlib.Pkg03Scoping06.prop_mutate_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.prop_mutate_plain

/-- info: 'SvelteStdlib.Pkg03Scoping06.noteExn_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.noteExn_grow

/-- info: 'SvelteStdlib.Pkg03Scoping06.fresh_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.fresh_grow

/-- info: 'SvelteStdlib.Pkg03Scoping06.runEffect_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.runEffect_grow

/-- info: 'SvelteStdlib.Pkg03Scoping06.runEffect_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.runEffect_other

/-- info: 'SvelteStdlib.Pkg03Scoping06.visit_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.visit_grow

/-- info: 'SvelteStdlib.Pkg03Scoping06.visit_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.visit_other

/-- info: 'SvelteStdlib.Pkg03Scoping06.visits_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.visits_grow

/-- info: 'SvelteStdlib.Pkg03Scoping06.fresh_outdated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.fresh_outdated

/-- info: 'SvelteStdlib.Pkg03Scoping06.visit_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.visit_runs

/-- info: 'SvelteStdlib.Pkg03Scoping06.visits_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.visits_run

/-- info: 'SvelteStdlib.Pkg03Scoping06.rounds_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.rounds_grow

/-- info: 'SvelteStdlib.Pkg03Scoping06.batch_grow_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.batch_grow_flush

/-- info: 'SvelteStdlib.Pkg03Scoping06.flush_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.flush_runs

/-- info: 'SvelteStdlib.Pkg03Scoping06.visits_upToDate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.visits_upToDate

/-- info: 'SvelteStdlib.Pkg03Scoping06.flush_upToDate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.flush_upToDate

/-- info: 'SvelteStdlib.Pkg03Scoping06.safeEq_obj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.safeEq_obj

/-- info: 'SvelteStdlib.Pkg03Scoping06.OpenTo.frame' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.OpenTo.frame

/-- info: 'SvelteStdlib.Pkg03Scoping06.passRun_object' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.passRun_object

/-- info: 'SvelteStdlib.Pkg03Scoping06.callAll_object' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.callAll_object

/-- info: 'SvelteStdlib.Pkg03Scoping06.callSet_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.callSet_object

/-- info: 'SvelteStdlib.Pkg03Scoping06.sets_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.sets_updates

/-- info: 'SvelteStdlib.Pkg03Scoping06.prop_mutate_plain_updates_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.prop_mutate_plain_updates_nothing

/-- info: 'SvelteStdlib.Pkg03Scoping06.bind_starts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.bind_starts

/-- info: 'SvelteStdlib.Pkg03Scoping06.reader_depends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reader_depends

/-- info: 'SvelteStdlib.Pkg03Scoping06.quiet_getKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.quiet_getKey

/-- info: 'SvelteStdlib.Pkg03Scoping06.quiet_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.quiet_root

/-- info: 'SvelteStdlib.Pkg03Scoping06.quiet_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.quiet_keeps

/-- info: 'SvelteStdlib.Pkg03Scoping06.quiet_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.quiet_same

/-- info: 'SvelteStdlib.Pkg03Scoping06.Pat.vals_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Pat.vals_names

/-- info: 'SvelteStdlib.Pkg03Scoping06.Elems.vals_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Elems.vals_names

/-- info: 'SvelteStdlib.Pkg03Scoping06.Props.vals_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Props.vals_names

/-- info: 'SvelteStdlib.Pkg03Scoping06.calls_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.calls_put

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignVar_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignVar_nil

/-- info: 'SvelteStdlib.Pkg03Scoping06.tgt_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.tgt_calls

/-- info: 'SvelteStdlib.Pkg03Scoping06.Assigns.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Assigns.append

/-- info: 'SvelteStdlib.Pkg03Scoping06.lit_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.lit_of

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignPat_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignPat_calls

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignElems_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignElems_calls

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignProps_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignProps_calls

/-- info: 'SvelteStdlib.Pkg03Scoping06.destr_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.destr_value

/-- info: 'SvelteStdlib.Pkg03Scoping06.destr_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.destr_store

/-- info: 'SvelteStdlib.Pkg03Scoping06.loop_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.loop_cons

/-- info: 'SvelteStdlib.Pkg03Scoping06.eval_forHead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.eval_forHead

/-- info: 'SvelteStdlib.Pkg03Scoping06.for_head_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.for_head_store

/-- info: 'SvelteStdlib.Pkg03Scoping06.for_head_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.for_head_calls

/-- info: 'SvelteStdlib.Pkg03Scoping06.Order.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Order.same

/-- info: 'SvelteStdlib.Pkg03Scoping06.Order.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Order.append

/-- info: 'SvelteStdlib.Pkg03Scoping06.member_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.member_calls

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignPat_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignPat_order

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignElems_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignElems_order

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignProps_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignProps_order

/-- info: 'SvelteStdlib.Pkg03Scoping06.legacy_let_is_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.legacy_let_is_state

/-- info: 'SvelteStdlib.Pkg03Scoping06.legacy_state_only' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.legacy_state_only

/-- info: 'SvelteStdlib.Pkg03Scoping06.runes_no_state' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.runes_no_state

/-- info: 'SvelteStdlib.Pkg03Scoping06.Pat.assigns_names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Pat.assigns_names

/-- info: 'SvelteStdlib.Pkg03Scoping06.Elems.assigns_names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Elems.assigns_names

/-- info: 'SvelteStdlib.Pkg03Scoping06.Props.assigns_names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Props.assigns_names

/-- info: 'SvelteStdlib.Pkg03Scoping06.assignName_ver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.assignName_ver

/-- info: 'SvelteStdlib.Pkg03Scoping06.name_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.name_assign

/-- info: 'SvelteStdlib.Pkg03Scoping06.legacy_reassign_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.legacy_reassign_updates

/-- info: 'SvelteStdlib.Pkg03Scoping06.reader_depends_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reader_depends_name

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_steps

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_fresh

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_noteExn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_noteExn

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_runEffect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_runEffect

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_visit

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_visits

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_rounds

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_flush

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_runProg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_runProg

/-- info: 'SvelteStdlib.Pkg03Scoping06.visit_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.visit_entry

/-- info: 'SvelteStdlib.Pkg03Scoping06.entry_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.entry_grow

/-- info: 'SvelteStdlib.Pkg03Scoping06.reach_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reach_entry

/-- info: 'SvelteStdlib.Pkg03Scoping06.visits_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.visits_other

/-- info: 'SvelteStdlib.Pkg03Scoping06.flush_from_arrive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.flush_from_arrive

/-- info: 'SvelteStdlib.Pkg03Scoping06.unsubCount_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.unsubCount_grow

/-- info: 'SvelteStdlib.Pkg03Scoping06.legacy_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.legacy_switch

/-- info: 'SvelteStdlib.Pkg03Scoping06.runes_reassign_inert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.runes_reassign_inert

/-- info: 'SvelteStdlib.Pkg03Scoping06.server_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.server_read

/-- info: 'SvelteStdlib.Pkg03Scoping06.server_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.server_once

/-- info: 'SvelteStdlib.Pkg03Scoping06.close_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.close_ends

/-- info: 'SvelteStdlib.Pkg03Scoping06.server_unsubscribed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.server_unsubscribed

/-- info: 'SvelteStdlib.Pkg03Scoping06.server_unsubscribed_throw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.server_unsubscribed_throw

/-- info: 'SvelteStdlib.Pkg03Scoping06.server_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.server_shape

/-- info: 'SvelteStdlib.Pkg03Scoping06.server_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.server_assign

/-- info: 'SvelteStdlib.Pkg03Scoping06.Examples.w1_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Examples.w1_reach

/-- info: 'SvelteStdlib.Pkg03Scoping06.Examples.w1_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Examples.w1_accepted

/-- info: 'SvelteStdlib.Pkg03Scoping06.Examples.w1_upToDate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Examples.w1_upToDate

/-- info: 'SvelteStdlib.Pkg03Scoping06.Examples.w2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Examples.w2_eq

/-- info: 'SvelteStdlib.Pkg03Scoping06.Examples.w2_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Examples.w2_reach

/-- info: 'SvelteStdlib.Pkg03Scoping06.Examples.w2_outdated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.Examples.w2_outdated

/-- info: 'SvelteStdlib.Pkg03Scoping06.refVal_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.refVal_world

/-- info: 'SvelteStdlib.Pkg03Scoping06.each_item_refs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.each_item_refs

/-- info: 'SvelteStdlib.Pkg03Scoping06.each_item_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.each_item_plain

/-- info: 'SvelteStdlib.Pkg03Scoping06.reads_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reads_before

/-- info: 'SvelteStdlib.Pkg03Scoping06.reads_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.reads_run

/-- info: 'SvelteStdlib.Pkg03Scoping06.tgt_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.tgt_assign

/-- info: 'SvelteStdlib.Pkg03Scoping06.iterates_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.iterates_obj

/-- info: 'SvelteStdlib.Pkg03Scoping06.for_statement_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.for_statement_calls

/-- info: 'SvelteStdlib.Pkg03Scoping06.each_item_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping06.each_item_nullish
