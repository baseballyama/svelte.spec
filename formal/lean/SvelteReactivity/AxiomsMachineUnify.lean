/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-unify): axiom audit. Each `#guard_msgs`
  fails the build if a theorem of `MachineUnifyFuel.lean`, `MachineUnifyTracking.lean`,
  `MachineUnifyServer.lean`, `MachineUnifyOnce.lean`, `MachineUnifyFrames.lean`,
  `MachineUnifyRootRuns.lean` or `MachineUnifyOnceRoots.lean` depends on anything beyond Lean's
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`.
-/
import SvelteReactivity.MachineUnifyOnceRoots

/-- info: 'SvelteReactivity.XM.halts_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.halts_le

/-- info: 'SvelteReactivity.XM.halts_of_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.halts_of_succ

/-- info: 'SvelteReactivity.XM.halts_of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.halts_of_eq

/-- info: 'SvelteReactivity.XM.KSub.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.KSub.refl

/-- info: 'SvelteReactivity.XM.KSub.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.KSub.trans

/-- info: 'SvelteReactivity.XM.countP_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.countP_mono

/-- info: 'SvelteReactivity.XM.countP_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.countP_lt

/-- info: 'SvelteReactivity.XM.KSub.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.KSub.le

/-- info: 'SvelteReactivity.XM.ksub_effs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.ksub_effs

/-- info: 'SvelteReactivity.XM.ksub_oset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ksub_oset

/-- info: 'SvelteReactivity.XM.ksub_oset'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ksub_oset'

/-- info: 'SvelteReactivity.XM.wr_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wr_next

/-- info: 'SvelteReactivity.XM.wrList_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wrList_next

/-- info: 'SvelteReactivity.XM.wrList_ksub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wrList_ksub

/-- info: 'SvelteReactivity.XM.ksub_wrList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ksub_wrList

/-- info: 'SvelteReactivity.XM.abortE_ksub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abortE_ksub

/-- info: 'SvelteReactivity.XM.teardownE_ksub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.teardownE_ksub

/-- info: 'SvelteReactivity.XM.clearKids_ksub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.clearKids_ksub

/-- info: 'SvelteReactivity.XM.clearKids_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.clearKids_lt

/-- info: 'SvelteReactivity.XM.detach_ksub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.detach_ksub

/-- info: 'SvelteReactivity.XM.unlink_ksub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.unlink_ksub

/-- info: 'SvelteReactivity.XM.kill_ksub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.kill_ksub

/-- info: 'SvelteReactivity.XM.markDead_ksub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.markDead_ksub

/-- info: 'SvelteReactivity.XM.destroy_ksub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.destroy_ksub

/-- info: 'SvelteReactivity.XM.gi_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.gi_all

/-- info: 'SvelteReactivity.XM.go_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.go_post

/-- info: 'SvelteReactivity.XM.destroy_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.destroy_halts

/-- info: 'SvelteReactivity.XM.keep_count_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.keep_count_le

/-- info: 'SvelteReactivity.XM.post_count_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.post_count_le

/-- info: 'SvelteReactivity.XM.exec_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.exec_halts

/-- info: 'SvelteReactivity.XM.runE_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.runE_halts

/-- info: 'SvelteReactivity.XM.round_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.round_halts

/-- info: 'SvelteReactivity.XM.flush_halts_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flush_halts_base

/-- info: 'SvelteReactivity.XM.flush_halts_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flush_halts_step

/-- info: 'SvelteReactivity.XM.flush_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flush_halts

/-- info: 'SvelteReactivity.XM.go_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.go_halts

/-- info: 'SvelteReactivity.XM.top_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.top_halts

/-- info: 'SvelteReactivity.XM.flush_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flush_completes

/-- info: 'SvelteReactivity.XM.RK.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.RK.refl

/-- info: 'SvelteReactivity.XM.RK.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.RK.trans

/-- info: 'SvelteReactivity.XM.rk_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.rk_eq

/-- info: 'SvelteReactivity.XM.rk_oset' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.rk_oset

/-- info: 'SvelteReactivity.XM.RootInv.rk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.RootInv.rk

/-- info: 'SvelteReactivity.XM.schedule_rk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.schedule_rk

/-- info: 'SvelteReactivity.XM.markAll_rk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.markAll_rk

/-- info: 'SvelteReactivity.XM.ensureBatch_rk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ensureBatch_rk

/-- info: 'SvelteReactivity.XM.addWrite_rk' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.addWrite_rk

/-- info: 'SvelteReactivity.XM.wr_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wr_rk

/-- info: 'SvelteReactivity.XM.wrList_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wrList_rk

/-- info: 'SvelteReactivity.XM.drainD_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.drainD_rk

/-- info: 'SvelteReactivity.XM.asgE_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.asgE_rk

/-- info: 'SvelteReactivity.XM.abortE_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abortE_rk

/-- info: 'SvelteReactivity.XM.teardownE_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.teardownE_rk

/-- info: 'SvelteReactivity.XM.clearKids_rk' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.clearKids_rk

/-- info: 'SvelteReactivity.XM.detach_rk' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.detach_rk

/-- info: 'SvelteReactivity.XM.unlink_rk' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.unlink_rk

/-- info: 'SvelteReactivity.XM.kill_rk' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.kill_rk

/-- info: 'SvelteReactivity.XM.markDead_rk' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.markDead_rk

/-- info: 'SvelteReactivity.XM.attach_rk' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.attach_rk

/-- info: 'SvelteReactivity.XM.setRq_rk' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.setRq_rk

/-- info: 'SvelteReactivity.XM.isDirtyE_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.isDirtyE_rk

/-- info: 'SvelteReactivity.XM.drop_rk' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.drop_rk

/-- info: 'SvelteReactivity.XM.tracksTop_true' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tracksTop_true

/-- info: 'SvelteReactivity.XM.readE_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.readE_root

/-- info: 'SvelteReactivity.XM.startRun_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.startRun_root

/-- info: 'SvelteReactivity.XM.passW_acc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.passW_acc

/-- info: 'SvelteReactivity.XM.root_pop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.root_pop

/-- info: 'SvelteReactivity.XM.commitRun_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.commitRun_root

/-- info: 'SvelteReactivity.XM.abruptRun_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abruptRun_root

/-- info: 'SvelteReactivity.XM.create_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.create_root

/-- info: 'SvelteReactivity.XM.good_frames' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.good_frames

/-- info: 'SvelteReactivity.XM.go_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.go_root

/-- info: 'SvelteReactivity.XM.mreach_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.mreach_root

/-- info: 'SvelteReactivity.XM.root_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.root_untracked

/-- info: 'SvelteReactivity.XM.SrvSame.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.SrvSame.refl

/-- info: 'SvelteReactivity.XM.SrvSame.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.SrvSame.trans

/-- info: 'SvelteReactivity.XM.ServerInv.same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.ServerInv.same

/-- info: 'SvelteReactivity.XM.wr_srv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wr_srv

/-- info: 'SvelteReactivity.XM.wrList_srv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wrList_srv

/-- info: 'SvelteReactivity.XM.drainD_srv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.drainD_srv

/-- info: 'SvelteReactivity.XM.markAll_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.markAll_none

/-- info: 'SvelteReactivity.XM.ensureBatch_srv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ensureBatch_srv

/-- info: 'SvelteReactivity.XM.asgE_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.asgE_srv

/-- info: 'SvelteReactivity.XM.drop_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.drop_srv

/-- info: 'SvelteReactivity.XM.settle_srv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.settle_srv

/-- info: 'SvelteReactivity.XM.live_srv' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.live_srv

/-- info: 'SvelteReactivity.XM.op_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.op_srv

/-- info: 'SvelteReactivity.XM.server_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.server_reach

/-- info: 'SvelteReactivity.XM.server_flushSync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.server_flushSync

/-- info: 'SvelteReactivity.XM.server_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.server_untracked

/-- info: 'SvelteReactivity.XM.abortD_lw' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abortD_lw

/-- info: 'SvelteReactivity.XM.commitX_lw' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.commitX_lw

/-- info: 'SvelteReactivity.XM.runX_lw' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.runX_lw

/-- info: 'SvelteReactivity.XM.checkDepsX_lw' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.checkDepsX_lw

/-- info: 'SvelteReactivity.XM.upd_lw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.upd_lw

/-- info: 'SvelteReactivity.XM.get_lw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.get_lw

/-- info: 'SvelteReactivity.XM.starts_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.starts_append

/-- info: 'SvelteReactivity.XM.EOK.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.EOK.refl

/-- info: 'SvelteReactivity.XM.EOK.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.EOK.trans

/-- info: 'SvelteReactivity.XM.eok_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.eok_same

/-- info: 'SvelteReactivity.XM.ev_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ev_nil

/-- info: 'SvelteReactivity.XM.ev_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ev_one

/-- info: 'SvelteReactivity.XM.eok_oset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.eok_oset

/-- info: 'SvelteReactivity.XM.eok_ev' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.eok_ev

/-- info: 'SvelteReactivity.XM.wrList_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.wrList_nil

/-- info: 'SvelteReactivity.XM.drainD_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.drainD_nil

/-- info: 'SvelteReactivity.XM.abortE_eok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abortE_eok

/-- info: 'SvelteReactivity.XM.teardownE_eok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.teardownE_eok

/-- info: 'SvelteReactivity.XM.clearKids_eok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.clearKids_eok

/-- info: 'SvelteReactivity.XM.detach_eok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.detach_eok

/-- info: 'SvelteReactivity.XM.markDead_eok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.markDead_eok

/-- info: 'SvelteReactivity.XM.readE_eok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.readE_eok

/-- info: 'SvelteReactivity.XM.isDirtyE_eok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.isDirtyE_eok

/-- info: 'SvelteReactivity.XM.setRq_eok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.setRq_eok

/-- info: 'SvelteReactivity.XM.startRun_nw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.startRun_nw

/-- info: 'SvelteReactivity.XM.passW_ws' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.passW_ws

/-- info: 'SvelteReactivity.XM.commit_tail' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.commit_tail

/-- info: 'SvelteReactivity.XM.commitRun_eok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.commitRun_eok

/-- info: 'SvelteReactivity.XM.abruptRun_eok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abruptRun_eok

/-- info: 'SvelteReactivity.XM.EOK.rb' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.EOK.rb

/-- info: 'SvelteReactivity.XM.RB.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.RB.trans

/-- info: 'SvelteReactivity.XM.RB.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.RB.mono

/-- info: 'SvelteReactivity.XM.round_exc_rb' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.round_exc_rb

/-- info: 'SvelteReactivity.XM.go_nw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.go_nw

/-- info: 'SvelteReactivity.XM.RI.nw' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.RI.nw

/-- info: 'SvelteReactivity.XM.ri_cong' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.ri_cong

/-- info: 'SvelteReactivity.XM.ri_of_nw' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ri_of_nw

/-- info: 'SvelteReactivity.XM.ri_schedule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ri_schedule

/-- info: 'SvelteReactivity.XM.ri_foldl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ri_foldl

/-- info: 'SvelteReactivity.XM.ri_markAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ri_markAll

/-- info: 'SvelteReactivity.XM.ri_ensureBatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ri_ensureBatch

/-- info: 'SvelteReactivity.XM.ri_oset' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.ri_oset

/-- info: 'SvelteReactivity.XM.ri_create' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.ri_create

/-- info: 'SvelteReactivity.XM.ri_attach' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.ri_attach

/-- info: 'SvelteReactivity.XM.ri_settle' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ri_settle

/-- info: 'SvelteReactivity.XM.ri_wr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ri_wr

/-- info: 'SvelteReactivity.XM.ri_drainD' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ri_drainD

/-- info: 'SvelteReactivity.XM.ri_asgE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ri_asgE

/-- info: 'SvelteReactivity.XM.mreach_ri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.mreach_ri

/-- info: 'SvelteReactivity.XM.flush_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flush_once

/-- info: 'SvelteReactivity.XM.flushSync_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flushSync_once

/-- info: 'SvelteReactivity.XM.RK.frs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.RK.frs

/-- info: 'SvelteReactivity.XM.startRun_frs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.startRun_frs

/-- info: 'SvelteReactivity.XM.commitRun_frs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.commitRun_frs

/-- info: 'SvelteReactivity.XM.readE_frs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.readE_frs

/-- info: 'SvelteReactivity.XM.create_frs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.create_frs

/-- info: 'SvelteReactivity.XM.go_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.go_iso

/-- info: 'SvelteReactivity.XM.spawn_keeps_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.spawn_keeps_reads

/-- info: 'SvelteReactivity.XM.flush_keeps_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flush_keeps_reads

/-- info: 'SvelteReactivity.XM.tc_prog' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_prog

/-- info: 'SvelteReactivity.XM.tc_kind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_kind

/-- info: 'SvelteReactivity.XM.tc_server' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_server

/-- info: 'SvelteReactivity.XM.tc_limit' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_limit

/-- info: 'SvelteReactivity.XM.tc_readE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_readE

/-- info: 'SvelteReactivity.XM.tc_tracksTop' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_tracksTop

/-- info: 'SvelteReactivity.XM.tc_wr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_wr

/-- info: 'SvelteReactivity.XM.tc_asgE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_asgE

/-- info: 'SvelteReactivity.XM.tc_startRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_startRun

/-- info: 'SvelteReactivity.XM.tc_teardownE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_teardownE

/-- info: 'SvelteReactivity.XM.tc_abortE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_abortE

/-- info: 'SvelteReactivity.XM.tc_commitRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_commitRun

/-- info: 'SvelteReactivity.XM.tc_checkDepsE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_checkDepsE

/-- info: 'SvelteReactivity.XM.tc_isDirtyE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_isDirtyE

/-- info: 'SvelteReactivity.XM.tc_pullE' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_pullE

/-- info: 'SvelteReactivity.XM.tc_drainD' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tc_drainD

/-- info: 'SvelteReactivity.XM.top_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.top_keep

/-- info: 'SvelteReactivity.XM.startRun_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.startRun_top

/-- info: 'SvelteReactivity.XM.go_tc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.go_tc

/-- info: 'SvelteReactivity.XM.tracking_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tracking_const

/-- info: 'SvelteReactivity.XM.tracking_const_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tracking_const_reach

/-- info: 'SvelteReactivity.XM.nrs_add' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_add

/-- info: 'SvelteReactivity.XM.nrs_same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_same

/-- info: 'SvelteReactivity.XM.nrs_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_keep

/-- info: 'SvelteReactivity.XM.foldl_sched' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.foldl_sched

/-- info: 'SvelteReactivity.XM.affected_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.affected_some

/-- info: 'SvelteReactivity.XM.nrs_markAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_markAll

/-- info: 'SvelteReactivity.XM.nrs_wr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_wr

/-- info: 'SvelteReactivity.XM.nrs_wrList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_wrList

/-- info: 'SvelteReactivity.XM.nrs_drainD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_drainD

/-- info: 'SvelteReactivity.XM.nrs_readE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_readE

/-- info: 'SvelteReactivity.XM.rd_effs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.rd_effs

/-- info: 'SvelteReactivity.XM.markAll_effs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.markAll_effs

/-- info: 'SvelteReactivity.XM.ensureBatch_effs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.ensureBatch_effs

/-- info: 'SvelteReactivity.XM.nrs_ensureBatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_ensureBatch

/-- info: 'SvelteReactivity.XM.nrs_schedIf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_schedIf

/-- info: 'SvelteReactivity.XM.commitRun_ev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.commitRun_ev

/-- info: 'SvelteReactivity.XM.abruptRun_ev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.abruptRun_ev

/-- info: 'SvelteReactivity.XM.nrs_asgE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_asgE

/-- info: 'SvelteReactivity.XM.rd_rk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.rd_rk

/-- info: 'SvelteReactivity.XM.si_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.si_keep

/-- info: 'SvelteReactivity.XM.Keep.si' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.Keep.si

/-- info: 'SvelteReactivity.XM.startRun_rs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.startRun_rs

/-- info: 'SvelteReactivity.XM.nrs_commitRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_commitRun

/-- info: 'SvelteReactivity.XM.nrs_abruptRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_abruptRun

/-- info: 'SvelteReactivity.XM.unlink_sched' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.unlink_sched

/-- info: 'SvelteReactivity.XM.kill_sched' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.kill_sched

/-- info: 'SvelteReactivity.XM.nrs_flushStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nrs_flushStep

/-- info: 'SvelteReactivity.XM.go_rs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.go_rs

/-- info: 'SvelteReactivity.XM.mreach_rs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.mreach_rs

/-- info: 'SvelteReactivity.XM.root_runs_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.root_runs_once

/-- info: 'SvelteReactivity.XM.root_never_scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.root_never_scheduled

/-- info: 'SvelteReactivity.XM.noWriteS_of' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.noWriteS_of

/-- info: 'SvelteReactivity.XM.NoWritesR.progS' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.NoWritesR.progS

/-- info: 'SvelteReactivity.XM.rootless_nw' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.rootless_nw

/-- info: 'SvelteReactivity.XM.rl_prog' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.rl_prog

/-- info: 'SvelteReactivity.XM.rl_server' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.rl_server

/-- info: 'SvelteReactivity.XM.rl_kind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.rl_kind

/-- info: 'SvelteReactivity.XM.rl_limit' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.rl_limit

/-- info: 'SvelteReactivity.XM.rl_readE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.rl_readE

/-- info: 'SvelteReactivity.XM.rl_tracksTop' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.rl_tracksTop

/-- info: 'SvelteReactivity.XM.rl_startRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.rl_startRun

/-- info: 'SvelteReactivity.XM.rl_teardownE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.rl_teardownE

/-- info: 'SvelteReactivity.XM.rl_abortE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.rl_abortE

/-- info: 'SvelteReactivity.XM.rl_pullE' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.rl_pullE

/-- info: 'SvelteReactivity.XM.rl_checkDepsE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.rl_checkDepsE

/-- info: 'SvelteReactivity.XM.rl_isDirtyE' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.rl_isDirtyE

/-- info: 'SvelteReactivity.XM.nw_cong' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nw_cong

/-- info: 'SvelteReactivity.XM.nw_create' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nw_create

/-- info: 'SvelteReactivity.XM.nw_attach' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nw_attach

/-- info: 'SvelteReactivity.XM.nodup_schedule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.nodup_schedule

/-- info: 'SvelteReactivity.XM.attach_sched' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.XM.attach_sched

/-- info: 'SvelteReactivity.XM.go_nws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.go_nws

/-- info: 'SvelteReactivity.XM.mreach_ri_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.mreach_ri_roots

/-- info: 'SvelteReactivity.XM.tpre_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.XM.tpre_of

/-- info: 'SvelteReactivity.XM.go_rl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.go_rl

/-- info: 'SvelteReactivity.XM.flush_once_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flush_once_of

/-- info: 'SvelteReactivity.XM.flush_once_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flush_once_roots

/-- info: 'SvelteReactivity.XM.flushSync_once_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.XM.flushSync_once_roots
