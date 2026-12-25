/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-05: the axioms of every theorem of
  Pkg03Scoping05*.lean (sec-annex-d-core-axioms). Only the standard axioms propext, Classical.choice and
  Quot.sound may appear.
-/
import SvelteStdlib.Pkg03Scoping05Examples

/-- info: 'SvelteStdlib.Pkg03Scoping05.SFrame.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.SFrame.refl

/-- info: 'SvelteStdlib.Pkg03Scoping05.SFrame.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.SFrame.trans

/-- info: 'SvelteStdlib.Pkg03Scoping05.ver_silent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.ver_silent

/-- info: 'SvelteStdlib.Pkg03Scoping05.ver_setSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.ver_setSrc

/-- info: 'SvelteStdlib.Pkg03Scoping05.setSrc_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.setSrc_frame

/-- info: 'SvelteStdlib.Pkg03Scoping05.note_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.note_frame

/-- info: 'SvelteStdlib.Pkg03Scoping05.silent_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.silent_frame

/-- info: 'SvelteStdlib.Pkg03Scoping05.got_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.got_frame

/-- info: 'SvelteStdlib.Pkg03Scoping05.passRun_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.passRun_frame

/-- info: 'SvelteStdlib.Pkg03Scoping05.sexec_ind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.sexec_ind

/-- info: 'SvelteStdlib.Pkg03Scoping05.sexec_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.sexec_frame

/-- info: 'SvelteStdlib.Pkg03Scoping05.sexec_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.sexec_err

/-- info: 'SvelteStdlib.Pkg03Scoping05.sexec_untracked' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.sexec_untracked

/-- info: 'SvelteStdlib.Pkg03Scoping05.sexec_by' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.sexec_by

/-- info: 'SvelteStdlib.Pkg03Scoping05.Grow.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Grow.refl

/-- info: 'SvelteStdlib.Pkg03Scoping05.Grow.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Grow.trans

/-- info: 'SvelteStdlib.Pkg03Scoping05.Grow.mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Grow.mem

/-- info: 'SvelteStdlib.Pkg03Scoping05.SFrame.grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.SFrame.grow

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_note' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_note

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_silent

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_same

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_setRec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_setRec

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_setEff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_setEff

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_touch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_touch

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_callUnsub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_callUnsub

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_release' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_release

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_subscribeTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_subscribeTo

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_newSub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_newSub

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_openRec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_openRec

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_clearRec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_clearRec

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_peek' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_peek

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_reopen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_reopen

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_storeGet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_storeGet

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_callSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_callSet

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_assignName' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_assignName

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_releaseAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_releaseAll

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_close

/-- info: 'SvelteStdlib.Pkg03Scoping05.Origin.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Origin.mono

/-- info: 'SvelteStdlib.Pkg03Scoping05.Steps.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Steps.trans

/-- info: 'SvelteStdlib.Pkg03Scoping05.Steps.grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Steps.grow

/-- info: 'SvelteStdlib.Pkg03Scoping05.Allowed.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Allowed.mono

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_doAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_doAct

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_exec

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_depsOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_depsOk

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_readDer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_readDer

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_execAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_execAll

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_noteErr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_noteErr

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_runTear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_runTear

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_doLife' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_doLife

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_lives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_lives

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_runEff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_runEff

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_visit

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_visits

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_batch

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_rounds

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_flush

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_ops

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_runOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_runOps

/-- info: 'SvelteStdlib.Pkg03Scoping05.reach_runOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.reach_runOps

/-- info: 'SvelteStdlib.Pkg03Scoping05.every_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.every_cons

/-- info: 'SvelteStdlib.Pkg03Scoping05.same_of_safeEq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.same_of_safeEq

/-- info: 'SvelteStdlib.Pkg03Scoping05.same_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.same_trans

/-- info: 'SvelteStdlib.Pkg03Scoping05.same_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.same_symm

/-- info: 'SvelteStdlib.Pkg03Scoping05.InvX.frs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.InvX.frs

/-- info: 'SvelteStdlib.Pkg03Scoping05.InvX.weaken' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.InvX.weaken

/-- info: 'SvelteStdlib.Pkg03Scoping05.inv_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.inv_init

/-- info: 'SvelteStdlib.Pkg03Scoping05.InvX.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.InvX.same

/-- info: 'SvelteStdlib.Pkg03Scoping05.InvX.note' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.InvX.note

/-- info: 'SvelteStdlib.Pkg03Scoping05.InvX.passed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.InvX.passed

/-- info: 'SvelteStdlib.Pkg03Scoping05.setSrc_rcd_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.setSrc_rcd_val

/-- info: 'SvelteStdlib.Pkg03Scoping05.InvX.setSig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.InvX.setSig

/-- info: 'SvelteStdlib.Pkg03Scoping05.setSrc_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.setSrc_sub

/-- info: 'SvelteStdlib.Pkg03Scoping05.setSrc_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.setSrc_val

/-- info: 'SvelteStdlib.Pkg03Scoping05.InvX.passRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.InvX.passRun

/-- info: 'SvelteStdlib.Pkg03Scoping05.InvX.sexec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.InvX.sexec

/-- info: 'SvelteStdlib.Pkg03Scoping05.callUnsub_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.callUnsub_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.release_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.release_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.release_tbl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.release_tbl

/-- info: 'SvelteStdlib.Pkg03Scoping05.touch_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.touch_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.mem_touch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.mem_touch

/-- info: 'SvelteStdlib.Pkg03Scoping05.touch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.touch_eq

/-- info: 'SvelteStdlib.Pkg03Scoping05.get_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.get_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.empty_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.empty_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.InvX.of_note' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.InvX.of_note

/-- info: 'SvelteStdlib.Pkg03Scoping05.clearRec_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.clearRec_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.dropRec_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.dropRec_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.newSub_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.newSub_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.openRec_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.openRec_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.setRes_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.setRes_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.subscribeTo_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.subscribeTo_post

/-- info: 'SvelteStdlib.Pkg03Scoping05.subscribeTo_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.subscribeTo_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.peek_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.peek_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.setUnsub_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.setUnsub_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.openRec_rec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.openRec_rec

/-- info: 'SvelteStdlib.Pkg03Scoping05.reopen_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.reopen_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.release_unsub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.release_unsub

/-- info: 'SvelteStdlib.Pkg03Scoping05.storeGet_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.storeGet_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.assignName_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.assignName_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.callSet_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.callSet_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.releaseAll_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.releaseAll_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.releaseAll_tbl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.releaseAll_tbl

/-- info: 'SvelteStdlib.Pkg03Scoping05.close_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.close_inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.Steps.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Steps.inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.Reach.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Reach.inv

/-- info: 'SvelteStdlib.Pkg03Scoping05.subscribe_untracked' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.subscribe_untracked

/-- info: 'SvelteStdlib.Pkg03Scoping05.subscribe_object' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.subscribe_object

/-- info: 'SvelteStdlib.Pkg03Scoping05.callUnsub_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.callUnsub_calls

/-- info: 'SvelteStdlib.Pkg03Scoping05.callUnsub_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.callUnsub_count

/-- info: 'SvelteStdlib.Pkg03Scoping05.contract_function' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.contract_function

/-- info: 'SvelteStdlib.Pkg03Scoping05.contract_object' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.contract_object

/-- info: 'SvelteStdlib.Pkg03Scoping05.contract_nullish' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.contract_nullish

/-- info: 'SvelteStdlib.Pkg03Scoping05.Accepted.nullish' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Accepted.nullish

/-- info: 'SvelteStdlib.Pkg03Scoping05.Accepted.obj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Accepted.obj

/-- info: 'SvelteStdlib.Pkg03Scoping05.storeGet_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.storeGet_same

/-- info: 'SvelteStdlib.Pkg03Scoping05.storeGet_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.storeGet_change

/-- info: 'SvelteStdlib.Pkg03Scoping05.storeGet_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.storeGet_gone

/-- info: 'SvelteStdlib.Pkg03Scoping05.accepted_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.accepted_of_ok

/-- info: 'SvelteStdlib.Pkg03Scoping05.reopen_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.reopen_post

/-- info: 'SvelteStdlib.Pkg03Scoping05.storeGet_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.storeGet_post

/-- info: 'SvelteStdlib.Pkg03Scoping05.readSrc_unviewed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.readSrc_unviewed

/-- info: 'SvelteStdlib.Pkg03Scoping05.store_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.store_value

/-- info: 'SvelteStdlib.Pkg03Scoping05.async_first_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.async_first_value

/-- info: 'SvelteStdlib.Pkg03Scoping05.store_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.store_nullish

/-- info: 'SvelteStdlib.Pkg03Scoping05.store_nullish_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.store_nullish_ok

/-- info: 'SvelteStdlib.Pkg03Scoping05.subscribeTo_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.subscribeTo_err

/-- info: 'SvelteStdlib.Pkg03Scoping05.callUnsub_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.callUnsub_err

/-- info: 'SvelteStdlib.Pkg03Scoping05.release_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.release_err

/-- info: 'SvelteStdlib.Pkg03Scoping05.invalid_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.invalid_shape

/-- info: 'SvelteStdlib.Pkg03Scoping05.storeGet_contract_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.storeGet_contract_nullish

/-- info: 'SvelteStdlib.Pkg03Scoping05.lastSub_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.lastSub_mem

/-- info: 'SvelteStdlib.Pkg03Scoping05.storeGet_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.storeGet_log

/-- info: 'SvelteStdlib.Pkg03Scoping05.first_evaluation_subscribes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.first_evaluation_subscribes

/-- info: 'SvelteStdlib.Pkg03Scoping05.store_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.store_change

/-- info: 'SvelteStdlib.Pkg03Scoping05.subscribe_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.subscribe_once

/-- info: 'SvelteStdlib.Pkg03Scoping05.same_store_no_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.same_store_no_call

/-- info: 'SvelteStdlib.Pkg03Scoping05.subs_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.subs_le_one

/-- info: 'SvelteStdlib.Pkg03Scoping05.subscribe_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.subscribe_at_most_once

/-- info: 'SvelteStdlib.Pkg03Scoping05.lazy_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.lazy_origin

/-- info: 'SvelteStdlib.Pkg03Scoping05.never_evaluated_never_subscribed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.never_evaluated_never_subscribed

/-- info: 'SvelteStdlib.Pkg03Scoping05.run_during_subscribe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.run_during_subscribe

/-- info: 'SvelteStdlib.Pkg03Scoping05.initial_sync_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.initial_sync_values

/-- info: 'SvelteStdlib.Pkg03Scoping05.Steps.more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Steps.more

/-- info: 'SvelteStdlib.Pkg03Scoping05.Reach.storeGet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Reach.storeGet

/-- info: 'SvelteStdlib.Pkg03Scoping05.Reach.callSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Reach.callSet

/-- info: 'SvelteStdlib.Pkg03Scoping05.Reach.exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Reach.exec

/-- info: 'SvelteStdlib.Pkg03Scoping05.Reach.ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Reach.ops

/-- info: 'SvelteStdlib.Pkg03Scoping05.ended_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.ended_once

/-- info: 'SvelteStdlib.Pkg03Scoping05.store_change_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.store_change_nullish

/-- info: 'SvelteStdlib.Pkg03Scoping05.unsubscribe_destroy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.unsubscribe_destroy

/-- info: 'SvelteStdlib.Pkg03Scoping05.close_gone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.close_gone

/-- info: 'SvelteStdlib.Pkg03Scoping05.unsubscribe_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.unsubscribe_at_most_once

/-- info: 'SvelteStdlib.Pkg03Scoping05.lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.lifetime

/-- info: 'SvelteStdlib.Pkg03Scoping05.stop_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.stop_keeps

/-- info: 'SvelteStdlib.Pkg03Scoping05.kept_sexec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.kept_sexec

/-- info: 'SvelteStdlib.Pkg03Scoping05.destroyed_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.destroyed_value

/-- info: 'SvelteStdlib.Pkg03Scoping05.destroying' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.destroying

/-- info: 'SvelteStdlib.Pkg03Scoping05.set_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.set_always

/-- info: 'SvelteStdlib.Pkg03Scoping05.other_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.other_records

/-- info: 'SvelteStdlib.Pkg03Scoping05.per_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.per_instance

/-- info: 'SvelteStdlib.Pkg03Scoping05.script_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.script_read

/-- info: 'SvelteStdlib.Pkg03Scoping05.callUnsub_by' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.callUnsub_by

/-- info: 'SvelteStdlib.Pkg03Scoping05.track_by' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.track_by

/-- info: 'SvelteStdlib.Pkg03Scoping05.storeGet_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.storeGet_untracked

/-- info: 'SvelteStdlib.Pkg03Scoping05.reaction_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.reaction_untracked

/-- info: 'SvelteStdlib.Pkg03Scoping05.Keep.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Keep.refl

/-- info: 'SvelteStdlib.Pkg03Scoping05.Keep.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Keep.trans

/-- info: 'SvelteStdlib.Pkg03Scoping05.SFrame.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.SFrame.keep

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_note' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_note

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_silent

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_same

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_setRec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_setRec

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_touch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_touch

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_callUnsub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_callUnsub

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_release' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_release

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_subscribeTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_subscribeTo

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_newSub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_newSub

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_openRec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_openRec

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_clearRec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_clearRec

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_peek' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_peek

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_reopen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_reopen

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_storeGet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_storeGet

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_callSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_callSet

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_assignName' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_assignName

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_releaseAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_releaseAll

/-- info: 'SvelteStdlib.Pkg03Scoping05.keep_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.keep_close

/-- info: 'SvelteStdlib.Pkg03Scoping05.run_versions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.run_versions

/-- info: 'SvelteStdlib.Pkg03Scoping05.same_obj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.same_obj

/-- info: 'SvelteStdlib.Pkg03Scoping05.equality_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.equality_object

/-- info: 'SvelteStdlib.Pkg03Scoping05.equality_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.equality_primitive

/-- info: 'SvelteStdlib.Pkg03Scoping05.Stale.grow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Stale.grow

/-- info: 'SvelteStdlib.Pkg03Scoping05.depsOk_stale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.depsOk_stale

/-- info: 'SvelteStdlib.Pkg03Scoping05.New.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.New.right

/-- info: 'SvelteStdlib.Pkg03Scoping05.New.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.New.left

/-- info: 'SvelteStdlib.Pkg03Scoping05.new_note' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.new_note

/-- info: 'SvelteStdlib.Pkg03Scoping05.runEff_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.runEff_new

/-- info: 'SvelteStdlib.Pkg03Scoping05.grow_commit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.grow_commit

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_waits

/-- info: 'SvelteStdlib.Pkg03Scoping05.visit_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.visit_runs

/-- info: 'SvelteStdlib.Pkg03Scoping05.visits_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.visits_run

/-- info: 'SvelteStdlib.Pkg03Scoping05.batch_grow_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.batch_grow_flush

/-- info: 'SvelteStdlib.Pkg03Scoping05.flush_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.flush_runs

/-- info: 'SvelteStdlib.Pkg03Scoping05.evaluation_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.evaluation_recorded

/-- info: 'SvelteStdlib.Pkg03Scoping05.depsOk_eff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.depsOk_eff

/-- info: 'SvelteStdlib.Pkg03Scoping05.exec_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.exec_eff

/-- info: 'SvelteStdlib.Pkg03Scoping05.readDer_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.readDer_eff

/-- info: 'SvelteStdlib.Pkg03Scoping05.runTear_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.runTear_eff

/-- info: 'SvelteStdlib.Pkg03Scoping05.effect_depends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.effect_depends

/-- info: 'SvelteStdlib.Pkg03Scoping05.store_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.store_update

/-- info: 'SvelteStdlib.Pkg03Scoping05.derived_updated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.derived_updated

/-- info: 'SvelteStdlib.Pkg03Scoping05.commit_version' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.commit_version

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_derWaits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_derWaits

/-- info: 'SvelteStdlib.Pkg03Scoping05.steps_derRes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.steps_derRes

/-- info: 'SvelteStdlib.Pkg03Scoping05.refresh_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.refresh_steps

/-- info: 'SvelteStdlib.Pkg03Scoping05.depsOk_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.depsOk_through

/-- info: 'SvelteStdlib.Pkg03Scoping05.batch_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.batch_split

/-- info: 'SvelteStdlib.Pkg03Scoping05.store_update_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.store_update_derived

/-- info: 'SvelteStdlib.Pkg03Scoping05.Settled.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Settled.of

/-- info: 'SvelteStdlib.Pkg03Scoping05.depsOk_settled' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.depsOk_settled

/-- info: 'SvelteStdlib.Pkg03Scoping05.readDer_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.readDer_settled

/-- info: 'SvelteStdlib.Pkg03Scoping05.visits_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.visits_settled

/-- info: 'SvelteStdlib.Pkg03Scoping05.flush_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.flush_settled

/-- info: 'SvelteStdlib.Pkg03Scoping05.no_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.no_update

/-- info: 'SvelteStdlib.Pkg03Scoping05.object_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.object_update

/-- info: 'SvelteStdlib.Pkg03Scoping05.NoRefused.back' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.NoRefused.back

/-- info: 'SvelteStdlib.Pkg03Scoping05.Synced.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Synced.of

/-- info: 'SvelteStdlib.Pkg03Scoping05.setSrc_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.setSrc_mem

/-- info: 'SvelteStdlib.Pkg03Scoping05.passRun_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.passRun_mem

/-- info: 'SvelteStdlib.Pkg03Scoping05.passRun_cell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.passRun_cell

/-- info: 'SvelteStdlib.Pkg03Scoping05.InvX.openCur' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.InvX.openCur

/-- info: 'SvelteStdlib.Pkg03Scoping05.sexec_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.sexec_other

/-- info: 'SvelteStdlib.Pkg03Scoping05.Synced.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Synced.same

/-- info: 'SvelteStdlib.Pkg03Scoping05.callUnsub_synced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.callUnsub_synced

/-- info: 'SvelteStdlib.Pkg03Scoping05.release_synced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.release_synced

/-- info: 'SvelteStdlib.Pkg03Scoping05.writable_subscribe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.writable_subscribe

/-- info: 'SvelteStdlib.Pkg03Scoping05.subscribeTo_synced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.subscribeTo_synced

/-- info: 'SvelteStdlib.Pkg03Scoping05.storeGet_synced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.storeGet_synced

/-- info: 'SvelteStdlib.Pkg03Scoping05.passRun_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.passRun_err

/-- info: 'SvelteStdlib.Pkg03Scoping05.callAll_synced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.callAll_synced

/-- info: 'SvelteStdlib.Pkg03Scoping05.callSet_synced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.callSet_synced

/-- info: 'SvelteStdlib.Pkg03Scoping05.synced_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.synced_of_steps

/-- info: 'SvelteStdlib.Pkg03Scoping05.Reach.synced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Reach.synced

/-- info: 'SvelteStdlib.Pkg03Scoping05.Fns.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Fns.of

/-- info: 'SvelteStdlib.Pkg03Scoping05.Fns.frame' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Fns.frame

/-- info: 'SvelteStdlib.Pkg03Scoping05.fns_callUnsub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.fns_callUnsub

/-- info: 'SvelteStdlib.Pkg03Scoping05.fns_release' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.fns_release

/-- info: 'SvelteStdlib.Pkg03Scoping05.fns_subscribeTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.fns_subscribeTo

/-- info: 'SvelteStdlib.Pkg03Scoping05.fns_openRec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.fns_openRec

/-- info: 'SvelteStdlib.Pkg03Scoping05.callUnsub_writable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.callUnsub_writable

/-- info: 'SvelteStdlib.Pkg03Scoping05.release_writable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.release_writable

/-- info: 'SvelteStdlib.Pkg03Scoping05.subscribeTo_writable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.subscribeTo_writable

/-- info: 'SvelteStdlib.Pkg03Scoping05.reopen_opened' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.reopen_opened

/-- info: 'SvelteStdlib.Pkg03Scoping05.peek_gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.peek_gone

/-- info: 'SvelteStdlib.Pkg03Scoping05.fns_peek' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.fns_peek

/-- info: 'SvelteStdlib.Pkg03Scoping05.reopen_gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.reopen_gone

/-- info: 'SvelteStdlib.Pkg03Scoping05.storeGet_gone_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.storeGet_gone_eq

/-- info: 'SvelteStdlib.Pkg03Scoping05.storeGet_opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.storeGet_opened

/-- info: 'SvelteStdlib.Pkg03Scoping05.Opened.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Opened.same

/-- info: 'SvelteStdlib.Pkg03Scoping05.opened_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.opened_of_steps

/-- info: 'SvelteStdlib.Pkg03Scoping05.Reach.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Reach.opened

/-- info: 'SvelteStdlib.Pkg03Scoping05.evaluation_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.evaluation_current

/-- info: 'SvelteStdlib.Pkg03Scoping05.sexec_mem_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.sexec_mem_other

/-- info: 'SvelteStdlib.Pkg03Scoping05.storeGet_cur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.storeGet_cur

/-- info: 'SvelteStdlib.Pkg03Scoping05.script_read_writable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.script_read_writable

/-- info: 'SvelteStdlib.Pkg03Scoping05.destroyed_writable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.destroyed_writable

/-- info: 'SvelteStdlib.Pkg03Scoping05.Examples.st1_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Examples.st1_reach

/-- info: 'SvelteStdlib.Pkg03Scoping05.Examples.st1_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg03Scoping05.Examples.st1_settled
