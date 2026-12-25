/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-ext): axiom audit. Each `#guard_msgs`
  fails the build if a theorem of `MachineDerived.lean`, `MachineDerivedProofs.lean`,
  `MachineBase.lean`, `MachineEffects.lean` or `MachineEffectProofs.lean` depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example
  `sorryAx`.
-/
import SvelteReactivity.MachineBase
import SvelteReactivity.MachineEffectProofs

/-- info: 'SvelteReactivity.XM.upd_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.upd_eq

/-- info: 'SvelteReactivity.XM.XProg.eval_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.XProg.eval_congr

/-- info: 'SvelteReactivity.XM.lookup_recordX_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.lookup_recordX_self

/-- info: 'SvelteReactivity.XM.recordX_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.recordX_prefix

/-- info: 'SvelteReactivity.XM.mem_recordX' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.mem_recordX

/-- info: 'SvelteReactivity.XM.lookup_isSome_recordX' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.lookup_isSome_recordX

/-- info: 'SvelteReactivity.XM.lookup_prefix' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.lookup_prefix

/-- info: 'SvelteReactivity.XM.fresh_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.fresh_der

/-- info: 'SvelteReactivity.XM.fresh_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.fresh_frame

/-- info: 'SvelteReactivity.XM.frame_cur' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.frame_cur

/-- info: 'SvelteReactivity.XM.Frame.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Frame.refl

/-- info: 'SvelteReactivity.XM.Frame.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Frame.trans

/-- info: 'SvelteReactivity.XM.Same.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.Same.refl

/-- info: 'SvelteReactivity.XM.Same.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.Same.trans

/-- info: 'SvelteReactivity.XM.curVer_le' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.curVer_le

/-- info: 'SvelteReactivity.XM.init_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.init_inv

/-- info: 'SvelteReactivity.XM.consistency' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.consistency

/-- info: 'SvelteReactivity.XM.fresh_frame_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.fresh_frame_lt

/-- info: 'SvelteReactivity.XM.VerStep.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.VerStep.refl

/-- info: 'SvelteReactivity.XM.VerStep.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.VerStep.trans

/-- info: 'SvelteReactivity.XM.VerStep.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.VerStep.record

/-- info: 'SvelteReactivity.XM.Mono.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Mono.refl

/-- info: 'SvelteReactivity.XM.Mono.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Mono.trans

/-- info: 'SvelteReactivity.XM.Mono.weaken' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Mono.weaken

/-- info: 'SvelteReactivity.XM.RecOK.frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.RecOK.frame

/-- info: 'SvelteReactivity.XM.RecOK.lookup_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.RecOK.lookup_val

/-- info: 'SvelteReactivity.XM.getIn_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.getIn_ok

/-- info: 'SvelteReactivity.XM.recOK_record' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.recOK_record

/-- info: 'SvelteReactivity.XM.lookup_record_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.lookup_record_val

/-- info: 'SvelteReactivity.XM.runX_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.runX_ok

/-- info: 'SvelteReactivity.XM.checkDepsX_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.checkDepsX_ok

/-- info: 'SvelteReactivity.XM.isDirtyX_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.isDirtyX_ok

/-- info: 'SvelteReactivity.XM.inv_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.inv_congr

/-- info: 'SvelteReactivity.XM.abortD_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abortD_fields

/-- info: 'SvelteReactivity.XM.sameR_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.sameR_some

/-- info: 'SvelteReactivity.XM.commitX_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.commitX_fields

/-- info: 'SvelteReactivity.XM.executeX_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.executeX_ok

/-- info: 'SvelteReactivity.XM.updStepX_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.updStepX_ok

/-- info: 'SvelteReactivity.XM.upd_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.upd_ok

/-- info: 'SvelteReactivity.XM.checkDepsX_id' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.checkDepsX_id

/-- info: 'SvelteReactivity.XM.upd_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.upd_fresh

/-- info: 'SvelteReactivity.XM.get_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.get_ok

/-- info: 'SvelteReactivity.XM.get_memo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.get_memo

/-- info: 'SvelteReactivity.XM.dependsOn_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.dependsOn_der

/-- info: 'SvelteReactivity.XM.setS_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.setS_cases

/-- info: 'SvelteReactivity.XM.setS_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.setS_inv

/-- info: 'SvelteReactivity.XM.setS_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.setS_fresh

/-- info: 'SvelteReactivity.XM.write_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.write_keeps

/-- info: 'SvelteReactivity.XM.untracked_not_dep' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.untracked_not_dep

/-- info: 'SvelteReactivity.XM.setS_not_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.setS_not_fresh

/-- info: 'SvelteReactivity.XM.dep_change_reruns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.dep_change_reruns

/-- info: 'SvelteReactivity.XM.override_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.override_ok

/-- info: 'SvelteReactivity.XM.assign_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.assign_cases

/-- info: 'SvelteReactivity.XM.assign_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.assign_ok

/-- info: 'SvelteReactivity.XM.assign_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.assign_get

/-- info: 'SvelteReactivity.XM.assign_get_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.assign_get_strict

/-- info: 'SvelteReactivity.XM.assign_notifies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.assign_notifies

/-- info: 'SvelteReactivity.XM.disconnectD_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.disconnectD_cases

/-- info: 'SvelteReactivity.XM.disconnectD_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.disconnectD_inv

/-- info: 'SvelteReactivity.XM.disconnect_aborts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.disconnect_aborts

/-- info: 'SvelteReactivity.XM.dreach_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.dreach_inv

/-- info: 'SvelteReactivity.XM.liftP_below' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.liftP_below

/-- info: 'SvelteReactivity.XM.ofBase_acyclic' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.ofBase_acyclic

/-- info: 'SvelteReactivity.XM.liftP_eval' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.liftP_eval

/-- info: 'SvelteReactivity.XM.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.agree

/-- info: 'SvelteReactivity.XM.get_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.get_agree

/-- info: 'SvelteReactivity.XM.get_agree_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.get_agree_base

/-- info: 'SvelteReactivity.XM.freshB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.freshB_iff

/-- info: 'SvelteReactivity.XM.fresh_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.fresh_keep

/-- info: 'SvelteReactivity.XM.reachB_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.reachB_congr

/-- info: 'SvelteReactivity.XM.CleanDeps.frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.CleanDeps.frame

/-- info: 'SvelteReactivity.XM.CleanDeps.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.CleanDeps.keep

/-- info: 'SvelteReactivity.XM.EffMono.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.EffMono.refl

/-- info: 'SvelteReactivity.XM.EffMono.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.EffMono.trans

/-- info: 'SvelteReactivity.XM.EffMono.dead' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.EffMono.dead

/-- info: 'SvelteReactivity.XM.live_dead' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.live_dead

/-- info: 'SvelteReactivity.XM.dirtyB_false_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.dirtyB_false_iff

/-- info: 'SvelteReactivity.XM.dirtyB_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.dirtyB_none

/-- info: 'SvelteReactivity.XM.dirtyB_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.dirtyB_frame

/-- info: 'SvelteReactivity.XM.dirtyB_oset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.dirtyB_oset

/-- info: 'SvelteReactivity.XM.live_oset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.live_oset

/-- info: 'SvelteReactivity.XM.effMono_oset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.effMono_oset

/-- info: 'SvelteReactivity.XM.Keep.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Keep.refl

/-- info: 'SvelteReactivity.XM.Keep.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Keep.trans

/-- info: 'SvelteReactivity.XM.running_of_stk' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.running_of_stk

/-- info: 'SvelteReactivity.XM.Keep.gi' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Keep.gi

/-- info: 'SvelteReactivity.XM.schedule_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.schedule_eq

/-- info: 'SvelteReactivity.XM.foldl_schedule_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.foldl_schedule_eq

/-- info: 'SvelteReactivity.XM.markAll_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.markAll_eq

/-- info: 'SvelteReactivity.XM.markRun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.markRun_eq

/-- info: 'SvelteReactivity.XM.mem_affected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.mem_affected

/-- info: 'SvelteReactivity.XM.ensureBatch_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ensureBatch_eq

/-- info: 'SvelteReactivity.XM.addWrite_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.addWrite_eq

/-- info: 'SvelteReactivity.XM.wr_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wr_cases

/-- info: 'SvelteReactivity.XM.dirty_change' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.dirty_change

/-- info: 'SvelteReactivity.XM.setS_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.setS_fields

/-- info: 'SvelteReactivity.XM.live_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.live_eq

/-- info: 'SvelteReactivity.XM.wr_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wr_keep

/-- info: 'SvelteReactivity.XM.wrList_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wrList_keep

/-- info: 'SvelteReactivity.XM.keep_dframe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.keep_dframe

/-- info: 'SvelteReactivity.XM.frame_lw' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.frame_lw

/-- info: 'SvelteReactivity.XM.drainD_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.drainD_keep

/-- info: 'SvelteReactivity.XM.keep_stk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.keep_stk

/-- info: 'SvelteReactivity.XM.recordTop_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.recordTop_keep

/-- info: 'SvelteReactivity.XM.setRq_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.setRq_keep

/-- info: 'SvelteReactivity.XM.keep_oset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.keep_oset

/-- info: 'SvelteReactivity.XM.keep_oset'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.keep_oset'

/-- info: 'SvelteReactivity.XM.clearKids_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.clearKids_keep

/-- info: 'SvelteReactivity.XM.detach_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.detach_keep

/-- info: 'SvelteReactivity.XM.abortE_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abortE_keep

/-- info: 'SvelteReactivity.XM.teardownE_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.teardownE_keep

/-- info: 'SvelteReactivity.XM.get_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.get_frame

/-- info: 'SvelteReactivity.XM.readE_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.readE_keep

/-- info: 'SvelteReactivity.XM.assignStep_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.assignStep_cases

/-- info: 'SvelteReactivity.XM.asgE_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.asgE_keep

/-- info: 'SvelteReactivity.XM.checkDepsE_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.checkDepsE_ok

/-- info: 'SvelteReactivity.XM.isDirtyE_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.isDirtyE_ok

/-- info: 'SvelteReactivity.XM.unlink_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.unlink_keep

/-- info: 'SvelteReactivity.XM.kill_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.kill_keep

/-- info: 'SvelteReactivity.XM.markDead_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.markDead_keep

/-- info: 'SvelteReactivity.XM.Post.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Post.refl

/-- info: 'SvelteReactivity.XM.Post.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Post.trans

/-- info: 'SvelteReactivity.XM.Keep.post' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Keep.post

/-- info: 'SvelteReactivity.XM.post_exc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.post_exc

/-- info: 'SvelteReactivity.XM.gi_exc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.gi_exc

/-- info: 'SvelteReactivity.XM.gi_ev' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.gi_ev

/-- info: 'SvelteReactivity.XM.gi_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.gi_cons

/-- info: 'SvelteReactivity.XM.gi_uncons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.gi_uncons

/-- info: 'SvelteReactivity.XM.live_none' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.live_none

/-- info: 'SvelteReactivity.XM.live_dead'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.live_dead'

/-- info: 'SvelteReactivity.XM.live_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.live_some

/-- info: 'SvelteReactivity.XM.dirtyB_oset_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.dirtyB_oset_ne

/-- info: 'SvelteReactivity.XM.live_oset_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.live_oset_ne

/-- info: 'SvelteReactivity.XM.running_push' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.running_push

/-- info: 'SvelteReactivity.XM.pending_of' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.pending_of

/-- info: 'SvelteReactivity.XM.wr_effs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wr_effs

/-- info: 'SvelteReactivity.XM.wrList_effs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wrList_effs

/-- info: 'SvelteReactivity.XM.abortE_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abortE_rec

/-- info: 'SvelteReactivity.XM.startRun_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.startRun_ok

/-- info: 'SvelteReactivity.XM.post_ev' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.post_ev

/-- info: 'SvelteReactivity.XM.post_oset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.post_oset

/-- info: 'SvelteReactivity.XM.schedule_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.schedule_keep

/-- info: 'SvelteReactivity.XM.ensureBatch_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ensureBatch_keep

/-- info: 'SvelteReactivity.XM.passW_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.passW_map

/-- info: 'SvelteReactivity.XM.gi_pop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.gi_pop

/-- info: 'SvelteReactivity.XM.gi_oset_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.gi_oset_cons

/-- info: 'SvelteReactivity.XM.commitRun_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.commitRun_ok

/-- info: 'SvelteReactivity.XM.abruptRun_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abruptRun_ok

/-- info: 'SvelteReactivity.XM.create_effs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.create_effs

/-- info: 'SvelteReactivity.XM.create_new' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.create_new

/-- info: 'SvelteReactivity.XM.create_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.create_same

/-- info: 'SvelteReactivity.XM.create_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.create_ok

/-- info: 'SvelteReactivity.XM.attach_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.attach_keep

/-- info: 'SvelteReactivity.XM.flushStep_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flushStep_ok

/-- info: 'SvelteReactivity.XM.roundPop_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.roundPop_ok

/-- info: 'SvelteReactivity.XM.roundPopNil_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.roundPopNil_ok

/-- info: 'SvelteReactivity.XM.gi_of_exc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.gi_of_exc

/-- info: 'SvelteReactivity.XM.excF' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.excF

/-- info: 'SvelteReactivity.XM.go_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.go_ok

/-- info: 'SvelteReactivity.XM.wr_false_stk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wr_false_stk

/-- info: 'SvelteReactivity.XM.wrList_stk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wrList_stk

/-- info: 'SvelteReactivity.XM.abortE_stk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abortE_stk

/-- info: 'SvelteReactivity.XM.rerun_aborts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.rerun_aborts

/-- info: 'SvelteReactivity.XM.destroy_aborts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.destroy_aborts

/-- info: 'SvelteReactivity.XM.flush_done' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flush_done

/-- info: 'SvelteReactivity.XM.nested_flush_new_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nested_flush_new_batch

/-- info: 'SvelteReactivity.XM.rounds_shared' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.rounds_shared

/-- info: 'SvelteReactivity.XM.destroyed_never_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.destroyed_never_runs

/-- info: 'SvelteReactivity.XM.unlink_ev' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.unlink_ev

/-- info: 'SvelteReactivity.XM.unlink_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.unlink_some

/-- info: 'SvelteReactivity.XM.markDead_ev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.markDead_ev

/-- info: 'SvelteReactivity.XM.markDead_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.markDead_dead

/-- info: 'SvelteReactivity.XM.destroy_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.destroy_last

/-- info: 'SvelteReactivity.XM.tracking_iff_recorded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tracking_iff_recorded

/-- info: 'SvelteReactivity.XM.disconnect_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.disconnect_keep

/-- info: 'SvelteReactivity.XM.TopInv.keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.TopInv.keep

/-- info: 'SvelteReactivity.XM.settle_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.settle_inv

/-- info: 'SvelteReactivity.XM.mreach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.mreach_inv

/-- info: 'SvelteReactivity.XM.no_lost_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.no_lost_updates

/-- info: 'SvelteReactivity.XM.flush_settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flush_settles

/-- info: 'SvelteReactivity.XM.server_inert' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.server_inert

/-- info: 'SvelteReactivity.XM.server_no_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.server_no_effects

/-- info: 'SvelteReactivity.XM.destroyE_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.destroyE_dead

/-- info: 'SvelteReactivity.XM.destroyKids_kills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.destroyKids_kills

/-- info: 'SvelteReactivity.XM.create_child' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.create_child

/-- info: 'SvelteReactivity.XM.spawn_last_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.spawn_last_child

/-- info: 'SvelteReactivity.XM.teardownE_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.teardownE_ev

/-- info: 'SvelteReactivity.XM.destroy_teardown_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.destroy_teardown_last

/-- info: 'SvelteReactivity.XM.rerun_teardown_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.rerun_teardown_first

/-- info: 'SvelteReactivity.XM.abort_reason_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abort_reason_error

/-- info: 'SvelteReactivity.XM.rounds_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.rounds_bounded

/-- info: 'SvelteReactivity.XM.flush_returns_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flush_returns_clean

/-- info: 'SvelteReactivity.XM.destroyE_dead_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.destroyE_dead_succ

/-- info: 'SvelteReactivity.XM.spawn_throw_destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.spawn_throw_destroyed
