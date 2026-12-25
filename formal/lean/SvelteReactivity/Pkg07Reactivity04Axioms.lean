/-
  Annex D.1, package 07-reactivity-04 (sec-reactivity-errors, sec-flushbatch, sec-processbatch): axiom audit of
  the theorems of `Pkg07Reactivity04*.lean`. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The
  checks of `Pkg07Reactivity04Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg07Reactivity04Examples

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Cmd.graph_limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Cmd.graph_limit

/-- info: 'SvelteReactivity.Pkg07Reactivity04.sk_e' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.sk_e

/-- info: 'SvelteReactivity.Pkg07Reactivity04.sk_acc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.sk_acc

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Em.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Em.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Em.weaken' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Em.weaken

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Em.rd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Em.rd

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Em.held' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Em.held

/-- info: 'SvelteReactivity.Pkg07Reactivity04.em_data' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.em_data

/-- info: 'SvelteReactivity.Pkg07Reactivity04.ver_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.ver_self

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Em.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Em.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity04.wr_em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.wr_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.wrList_em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.wrList_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.readE_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.readE_ver

/-- info: 'SvelteReactivity.Pkg07Reactivity04.readE_em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.readE_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.asgE_em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.asgE_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.isDirtyE_em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.isDirtyE_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.schedule_em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.schedule_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.ensureBatch_em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.ensureBatch_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.vi_oset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.vi_oset

/-- info: 'SvelteReactivity.Pkg07Reactivity04.em_oset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.em_oset

/-- info: 'SvelteReactivity.Pkg07Reactivity04.clearKids_em' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.clearKids_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.detach_em' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.detach_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.unlink_em' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.unlink_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.kill_em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.kill_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.markDead_em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.markDead_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.teardownE_em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.teardownE_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.abortE_em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.abortE_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.unlink_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.unlink_rec

/-- info: 'SvelteReactivity.Pkg07Reactivity04.unlink_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.unlink_full

/-- info: 'SvelteReactivity.Pkg07Reactivity04.attachB_em' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.attachB_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.addWrite_sk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.addWrite_sk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.wr_sk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.wr_sk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.wrList_sk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.wrList_sk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.drainD_sk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.drainD_sk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.readE_sk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.readE_sk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.asgE_sk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.asgE_sk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.isDirtyE_sk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.isDirtyE_sk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.teardownE_sk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.teardownE_sk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.abortE_sk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.abortE_sk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.clearKids_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.clearKids_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.detach_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.detach_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.markDead_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.markDead_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.attachB_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.attachB_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.schedule_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.schedule_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.ensureBatch_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.ensureBatch_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.passW_sk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.passW_sk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Seen.pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Seen.pre

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Seen.post' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Seen.post

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Pg.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Pg.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Pg.drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Pg.drop

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Pg.weaken' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Pg.weaken

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Hl.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Hl.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.HeldX.lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.HeldX.lt

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Hl.drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Hl.drop

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Hl.weaken' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Hl.weaken

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Sm.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Sm.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Sm.drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Sm.drop

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Sm.weaken' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Sm.weaken

/-- info: 'SvelteReactivity.Pkg07Reactivity04.heldX_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.heldX_same

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Pg.of_em' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Pg.of_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Sm.of_em' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Sm.of_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Pg.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Pg.same

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Pg.oset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Pg.oset

/-- info: 'SvelteReactivity.Pkg07Reactivity04.heldX_oset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.heldX_oset

/-- info: 'SvelteReactivity.Pkg07Reactivity04.running_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.running_sub

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Bs.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Bs.of

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Sm.bs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Sm.bs

/-- info: 'SvelteReactivity.Pkg07Reactivity04.clearKids_un' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.clearKids_un

/-- info: 'SvelteReactivity.Pkg07Reactivity04.kidsOf_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.kidsOf_lt

/-- info: 'SvelteReactivity.Pkg07Reactivity04.startRun_pg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.startRun_pg

/-- info: 'SvelteReactivity.Pkg07Reactivity04.commitRun_pg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.commitRun_pg

/-- info: 'SvelteReactivity.Pkg07Reactivity04.popRun_pg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.popRun_pg

/-- info: 'SvelteReactivity.Pkg07Reactivity04.createP_pg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.createP_pg

/-- info: 'SvelteReactivity.Pkg07Reactivity04.setRan_sm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.setRan_sm

/-- info: 'SvelteReactivity.Pkg07Reactivity04.interp_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.interp_mono

/-- info: 'SvelteReactivity.Pkg07Reactivity04.interp_done' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.interp_done

/-- info: 'SvelteReactivity.Pkg07Reactivity04.interp_perform' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.interp_perform

/-- info: 'SvelteReactivity.Pkg07Reactivity04.interp_bind' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.interp_bind

/-- info: 'SvelteReactivity.Pkg07Reactivity04.interp_seqE' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.interp_seqE

/-- info: 'SvelteReactivity.Pkg07Reactivity04.seqO_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.seqO_some

/-- info: 'SvelteReactivity.Pkg07Reactivity04.goB_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.goB_succ

/-- info: 'SvelteReactivity.Pkg07Reactivity04.goB_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.goB_mono

/-- info: 'SvelteReactivity.Pkg07Reactivity04.ev_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.ev_unique

/-- info: 'SvelteReactivity.Pkg07Reactivity04.run_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.run_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity04.run_goB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.run_goB

/-- info: 'SvelteReactivity.Pkg07Reactivity04.interp_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.interp_run

/-- info: 'SvelteReactivity.Pkg07Reactivity04.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.run_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity04.all_done' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.all_done

/-- info: 'SvelteReactivity.Pkg07Reactivity04.all_perform' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.all_perform

/-- info: 'SvelteReactivity.Pkg07Reactivity04.all_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.all_bind

/-- info: 'SvelteReactivity.Pkg07Reactivity04.all_seqE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.all_seqE

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Pr.All.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Pr.All.mono

/-- info: 'SvelteReactivity.Pkg07Reactivity04.all_interp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.all_interp

/-- info: 'SvelteReactivity.Pkg07Reactivity04.hoare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.hoare

/-- info: 'SvelteReactivity.Pkg07Reactivity04.all_and' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.all_and

/-- info: 'SvelteReactivity.Pkg07Reactivity04.all_true' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.all_true

/-- info: 'SvelteReactivity.Pkg07Reactivity04.hoare_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.hoare_add

/-- info: 'SvelteReactivity.Pkg07Reactivity04.pcall_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.pcall_pre

/-- info: 'SvelteReactivity.Pkg07Reactivity04.path_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.path_pre

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Path.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Path.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Path.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Path.mono

/-- info: 'SvelteReactivity.Pkg07Reactivity04.pcall_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.pcall_bind

/-- info: 'SvelteReactivity.Pkg07Reactivity04.pcall_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.pcall_done

/-- info: 'SvelteReactivity.Pkg07Reactivity04.pcall_perform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.pcall_perform

/-- info: 'SvelteReactivity.Pkg07Reactivity04.pcall_seqE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.pcall_seqE

/-- info: 'SvelteReactivity.Pkg07Reactivity04.interp_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.interp_total

/-- info: 'SvelteReactivity.Pkg07Reactivity04.run_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.run_total

/-- info: 'SvelteReactivity.Pkg07Reactivity04.pcall_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.pcall_none

/-- info: 'SvelteReactivity.Pkg07Reactivity04.pcall_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.pcall_run

/-- info: 'SvelteReactivity.Pkg07Reactivity04.path_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.path_none

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_invoke' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_invoke

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_up

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_handle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_handle

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_tear' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_tear

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_kids' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_kids

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_destroy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_destroy

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_run

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_spawn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_spawn

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_visits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_visits

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_round' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_round

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_flush' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_tasks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_tasks

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_sync' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_sync

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_ret' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_ret

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_throw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_throw

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_read' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_read

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_readU' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_readU

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_write' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_write

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_assign' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_assign

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_exec_spawn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_exec_spawn

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_exec_destroy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_exec_destroy

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_exec_flush' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_exec_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Dropped.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Dropped.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Dropped.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Dropped.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.dropB_dropped' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.dropB_dropped

/-- info: 'SvelteReactivity.Pkg07Reactivity04.passes_done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.passes_done

/-- info: 'SvelteReactivity.Pkg07Reactivity04.passes_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.passes_bind

/-- info: 'SvelteReactivity.Pkg07Reactivity04.all_passes_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.all_passes_bind

/-- info: 'SvelteReactivity.Pkg07Reactivity04.all_passes_seqE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.all_passes_seqE

/-- info: 'SvelteReactivity.Pkg07Reactivity04.all_passes_perform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.all_passes_perform

/-- info: 'SvelteReactivity.Pkg07Reactivity04.all_passes_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.all_passes_done

/-- info: 'SvelteReactivity.Pkg07Reactivity04.ft_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.ft_passes

/-- info: 'SvelteReactivity.Pkg07Reactivity04.exec_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.exec_last

/-- info: 'SvelteReactivity.Pkg07Reactivity04.et_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.et_passes

/-- info: 'SvelteReactivity.Pkg07Reactivity04.path_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.path_throws

/-- info: 'SvelteReactivity.Pkg07Reactivity04.fn_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.fn_run

/-- info: 'SvelteReactivity.Pkg07Reactivity04.mem_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.mem_ordered

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Bs.log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Bs.log

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Bs.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Bs.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Bs.em' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Bs.em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Bs.em0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Bs.em0

/-- info: 'SvelteReactivity.Pkg07Reactivity04.live_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.live_of

/-- info: 'SvelteReactivity.Pkg07Reactivity04.live_isSome' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.live_isSome

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Bs.clear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Bs.clear

/-- info: 'SvelteReactivity.Pkg07Reactivity04.topEff_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.topEff_isSome

/-- info: 'SvelteReactivity.Pkg07Reactivity04.exec_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.exec_trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.exec_sm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.exec_sm

/-- info: 'SvelteReactivity.Pkg07Reactivity04.sm_stk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.sm_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity04.task_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.task_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity04.nearest_or_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.nearest_or_none

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Nearest.spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Nearest.spec

/-- info: 'SvelteReactivity.Pkg07Reactivity04.NoLive.spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.NoLive.spec

/-- info: 'SvelteReactivity.Pkg07Reactivity04.noLive_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.noLive_of

/-- info: 'SvelteReactivity.Pkg07Reactivity04.up_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.up_nearest

/-- info: 'SvelteReactivity.Pkg07Reactivity04.up_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.up_none

/-- info: 'SvelteReactivity.Pkg07Reactivity04.up_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.up_live

/-- info: 'SvelteReactivity.Pkg07Reactivity04.handle_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.handle_log

/-- info: 'SvelteReactivity.Pkg07Reactivity04.teardownE_effs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.teardownE_effs

/-- info: 'SvelteReactivity.Pkg07Reactivity04.popRun_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.popRun_same

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Nearest.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Nearest.congr

/-- info: 'SvelteReactivity.Pkg07Reactivity04.NoLive.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.NoLive.congr

/-- info: 'SvelteReactivity.Pkg07Reactivity04.effect_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.effect_boundary

/-- info: 'SvelteReactivity.Pkg07Reactivity04.effect_boundary_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.effect_boundary_event

/-- info: 'SvelteReactivity.Pkg07Reactivity04.effect_destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.effect_destroyed

/-- info: 'SvelteReactivity.Pkg07Reactivity04.run_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.run_starts

/-- info: 'SvelteReactivity.Pkg07Reactivity04.effect_destroyed_continues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.effect_destroyed_continues

/-- info: 'SvelteReactivity.Pkg07Reactivity04.throw_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.throw_none

/-- info: 'SvelteReactivity.Pkg07Reactivity04.flush_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.flush_drops

/-- info: 'SvelteReactivity.Pkg07Reactivity04.path_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.path_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity04.start_bs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.start_bs

/-- info: 'SvelteReactivity.Pkg07Reactivity04.runOp_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.runOp_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity04.runOp_flush'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.runOp_flush'

/-- info: 'SvelteReactivity.Pkg07Reactivity04.flush_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.flush_throws

/-- info: 'SvelteReactivity.Pkg07Reactivity04.effect_no_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.effect_no_boundary

/-- info: 'SvelteReactivity.Pkg07Reactivity04.idle_flush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.idle_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity04.teardown_invokes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.teardown_invokes

/-- info: 'SvelteReactivity.Pkg07Reactivity04.invoke_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.invoke_nearest

/-- info: 'SvelteReactivity.Pkg07Reactivity04.invoke_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.invoke_none

/-- info: 'SvelteReactivity.Pkg07Reactivity04.kids_continue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.kids_continue

/-- info: 'SvelteReactivity.Pkg07Reactivity04.teardown_no_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.teardown_no_boundary

/-- info: 'SvelteReactivity.Pkg07Reactivity04.hoare_add2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.hoare_add2

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Sv.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Sv.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Sv.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Sv.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Sv.of_em' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Sv.of_em

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Below.chain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Below.chain

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Chain.sv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Chain.sv

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Below.sv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Below.sv

/-- info: 'SvelteReactivity.Pkg07Reactivity04.parentOf_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.parentOf_lt

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Chain.le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Chain.le

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Below.lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Below.lt

/-- info: 'SvelteReactivity.Pkg07Reactivity04.kids_below' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.kids_below

/-- info: 'SvelteReactivity.Pkg07Reactivity04.GoodB.sv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.GoodB.sv

/-- info: 'SvelteReactivity.Pkg07Reactivity04.liveB_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.liveB_same

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_below

/-- info: 'SvelteReactivity.Pkg07Reactivity04.below_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.below_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity04.handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.handled

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Torn.pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Torn.pre

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Torn.post' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Torn.post

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Dz.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Dz.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Dz.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Dz.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Dz.kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Dz.kind

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Dz.dead' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Dz.dead

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Kp.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Kp.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Kp.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Kp.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity04.clearKids_dz' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.clearKids_dz

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Kp.clear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Kp.clear

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_destr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_destr

/-- info: 'SvelteReactivity.Pkg07Reactivity04.destr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.destr_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity04.sub_torn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.sub_torn

/-- info: 'SvelteReactivity.Pkg07Reactivity04.teardowns_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.teardowns_run

/-- info: 'SvelteReactivity.Pkg07Reactivity04.teardowns_run_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.teardowns_run_kids

/-- info: 'SvelteReactivity.Pkg07Reactivity04.destroy_in_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.destroy_in_boundary

/-- info: 'SvelteReactivity.Pkg07Reactivity04.How.task_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.How.task_cases

/-- info: 'SvelteReactivity.Pkg07Reactivity04.idle_init' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.idle_init

/-- info: 'SvelteReactivity.Pkg07Reactivity04.settle_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.settle_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity04.start_sm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.start_sm

/-- info: 'SvelteReactivity.Pkg07Reactivity04.op_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.op_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity04.reach_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.reach_idle

/-- info: 'SvelteReactivity.Pkg07Reactivity04.after_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.after_refl

/-- info: 'SvelteReactivity.Pkg07Reactivity04.After.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.After.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.later_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.later_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity04.flush_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.flush_empty

/-- info: 'SvelteReactivity.Pkg07Reactivity04.flush_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.flush_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity04.reach_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.reach_self

/-- info: 'SvelteReactivity.Pkg07Reactivity04.set_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.set_schedules

/-- info: 'SvelteReactivity.Pkg07Reactivity04.reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.reruns

/-- info: 'SvelteReactivity.Pkg07Reactivity04.reruns_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.reruns_derived

/-- info: 'SvelteReactivity.Pkg07Reactivity04.next_scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.next_scheduled

/-- info: 'SvelteReactivity.Pkg07Reactivity04.mem_recordX_sig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.mem_recordX_sig

/-- info: 'SvelteReactivity.Pkg07Reactivity04.failed_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.failed_reads

/-- info: 'SvelteReactivity.Pkg07Reactivity04.own_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.own_write

/-- info: 'SvelteReactivity.Pkg07Reactivity04.rounds_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.rounds_snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity04.logOK_snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.logOK_snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity04.CQ.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.CQ.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.dt_lp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.dt_lp

/-- info: 'SvelteReactivity.Pkg07Reactivity04.CE.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.CE.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.CE.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.CE.of

/-- info: 'SvelteReactivity.Pkg07Reactivity04.CE.k' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.CE.k

/-- info: 'SvelteReactivity.Pkg07Reactivity04.CQ.k' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.CQ.k

/-- info: 'SvelteReactivity.Pkg07Reactivity04.post_frames' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.post_frames

/-- info: 'SvelteReactivity.Pkg07Reactivity04.CK.ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.CK.ce

/-- info: 'SvelteReactivity.Pkg07Reactivity04.ce_emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.ce_emit

/-- info: 'SvelteReactivity.Pkg07Reactivity04.commitRun_count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.commitRun_count

/-- info: 'SvelteReactivity.Pkg07Reactivity04.popRun_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.popRun_count

/-- info: 'SvelteReactivity.Pkg07Reactivity04.setRan_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.setRan_count

/-- info: 'SvelteReactivity.Pkg07Reactivity04.attachB_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.attachB_count

/-- info: 'SvelteReactivity.Pkg07Reactivity04.sched_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.sched_count

/-- info: 'SvelteReactivity.Pkg07Reactivity04.clearKids_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.clearKids_count

/-- info: 'SvelteReactivity.Pkg07Reactivity04.detach_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.detach_count

/-- info: 'SvelteReactivity.Pkg07Reactivity04.markDead_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.markDead_count

/-- info: 'SvelteReactivity.Pkg07Reactivity04.startRun_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.startRun_count

/-- info: 'SvelteReactivity.Pkg07Reactivity04.step_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.step_count

/-- info: 'SvelteReactivity.Pkg07Reactivity04.count_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.count_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity04.start_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.start_count

/-- info: 'SvelteReactivity.Pkg07Reactivity04.reach_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.reach_limit

/-- info: 'SvelteReactivity.Pkg07Reactivity04.isDirtyE_limit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.isDirtyE_limit

/-- info: 'SvelteReactivity.Pkg07Reactivity04.stepB_limit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.stepB_limit

/-- info: 'SvelteReactivity.Pkg07Reactivity04.interp_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.interp_congr

/-- info: 'SvelteReactivity.Pkg07Reactivity04.limit_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.limit_free

/-- info: 'SvelteReactivity.Pkg07Reactivity04.log_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.log_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity04.up_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.up_err

/-- info: 'SvelteReactivity.Pkg07Reactivity04.invoke_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.invoke_err

/-- info: 'SvelteReactivity.Pkg07Reactivity04.depth_hard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.depth_hard

/-- info: 'SvelteReactivity.Pkg07Reactivity04.depth_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.depth_step

/-- info: 'SvelteReactivity.Pkg07Reactivity04.depth_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.depth_boundary

/-- info: 'SvelteReactivity.Pkg07Reactivity04.depth_unhandled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.depth_unhandled

/-- info: 'SvelteReactivity.Pkg07Reactivity04.never_settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.never_settles

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Kf.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Kf.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Kf.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Kf.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Kf.oset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Kf.oset

/-- info: 'SvelteReactivity.Pkg07Reactivity04.clearKids_kf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.clearKids_kf

/-- info: 'SvelteReactivity.Pkg07Reactivity04.detach_kf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.detach_kf

/-- info: 'SvelteReactivity.Pkg07Reactivity04.markDead_kf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.markDead_kf

/-- info: 'SvelteReactivity.Pkg07Reactivity04.teardownE_kf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.teardownE_kf

/-- info: 'SvelteReactivity.Pkg07Reactivity04.sumK_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.sumK_le

/-- info: 'SvelteReactivity.Pkg07Reactivity04.sumK_clear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.sumK_clear

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Kf.phi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Kf.phi

/-- info: 'SvelteReactivity.Pkg07Reactivity04.clear_phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.clear_phi

/-- info: 'SvelteReactivity.Pkg07Reactivity04.dt_kf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.dt_kf

/-- info: 'SvelteReactivity.Pkg07Reactivity04.all_pair' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.all_pair

/-- info: 'SvelteReactivity.Pkg07Reactivity04.destruction_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.destruction_total

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Returns.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Returns.call

/-- info: 'SvelteReactivity.Pkg07Reactivity04.total_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.total_of

/-- info: 'SvelteReactivity.Pkg07Reactivity04.run_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.run_ends

/-- info: 'SvelteReactivity.Pkg07Reactivity04.visits_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.visits_end

/-- info: 'SvelteReactivity.Pkg07Reactivity04.round_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.round_ends

/-- info: 'SvelteReactivity.Pkg07Reactivity04.flush_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.flush_calls

/-- info: 'SvelteReactivity.Pkg07Reactivity04.flush_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.flush_total

/-- info: 'SvelteReactivity.Pkg07Reactivity04.flush_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.flush_outcome

/-- info: 'SvelteReactivity.Pkg07Reactivity04.flush_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.flush_rounds

/-- info: 'SvelteReactivity.Pkg07Reactivity04.micro_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.micro_ends

/-- info: 'SvelteReactivity.Pkg07Reactivity04.sync_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.sync_ends

/-- info: 'SvelteReactivity.Pkg07Reactivity04.depth_thrown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.depth_thrown

/-- info: 'SvelteReactivity.Pkg07Reactivity04.endless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.endless

/-- info: 'SvelteReactivity.Pkg07Reactivity04.returns_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.returns_of

/-- info: 'SvelteReactivity.Pkg07Reactivity04.function_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.function_total

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.callsFind_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.callsFind_sound

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.callsAll_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.callsAll_sound

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.find_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.find_path

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.every_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.every_path

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.etB_et' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.etB_et

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.rdB_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.rdB_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.unsettled_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.unsettled_of

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.near_nearest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.near_nearest

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.near_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.near_none

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.acyclic

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.ops_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.ops_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.after_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.after_idle

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.renders_itself' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.renders_itself

/-- info: 'SvelteReactivity.Pkg07Reactivity04.NoLive.unhandled' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.NoLive.unhandled

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Unhandled.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Unhandled.congr

/-- info: 'SvelteReactivity.Pkg07Reactivity04.handle_unable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.handle_unable

/-- info: 'SvelteReactivity.Pkg07Reactivity04.up_unhandled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.up_unhandled

/-- info: 'SvelteReactivity.Pkg07Reactivity04.unhandled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.unhandled_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity04.invoke_unhandled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.invoke_unhandled

/-- info: 'SvelteReactivity.Pkg07Reactivity04.teardown_unhandled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.teardown_unhandled

/-- info: 'SvelteReactivity.Pkg07Reactivity04.commitRun_dead' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.commitRun_dead

/-- info: 'SvelteReactivity.Pkg07Reactivity04.late_teardown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.late_teardown

/-- info: 'SvelteReactivity.Pkg07Reactivity04.late_teardown_unhandled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.late_teardown_unhandled

/-- info: 'SvelteReactivity.Pkg07Reactivity04.schedule_last' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.schedule_last

/-- info: 'SvelteReactivity.Pkg07Reactivity04.round_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.round_last

/-- info: 'SvelteReactivity.Pkg07Reactivity04.write_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.write_schedules

/-- info: 'SvelteReactivity.Pkg07Reactivity04.failed_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.failed_current

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Rm.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Rm.next

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Rm.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Rm.same

/-- info: 'SvelteReactivity.Pkg07Reactivity04.pcall_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.pcall_all

/-- info: 'SvelteReactivity.Pkg07Reactivity04.rt_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.rt_step

/-- info: 'SvelteReactivity.Pkg07Reactivity04.rt_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.rt_path

/-- info: 'SvelteReactivity.Pkg07Reactivity04.write_in_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.write_in_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity04.Examples.rtB_rt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity04.Examples.rtB_rt
