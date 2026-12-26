/-
  Annex D.1, package 07-reactivity-06 (sec-reactivity-reading, sec-isdirty, sec-reactivity-equality,
  sec-scheduleselfinvalidation): axiom audit of the theorems of `Pkg07Reactivity06*.lean`. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The checks of
  `Pkg07Reactivity06Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg07Reactivity06Examples
import SvelteReactivity.Pkg07Reactivity06Ext

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Ex.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Ex.mono

/-- info: 'SvelteReactivity.Pkg07Reactivity06.addRx_uniq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.addRx_uniq

/-- info: 'SvelteReactivity.Pkg07Reactivity06.dropRx_uniq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.dropRx_uniq

/-- info: 'SvelteReactivity.Pkg07Reactivity06.removeDer_uniq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.removeDer_uniq

/-- info: 'SvelteReactivity.Pkg07Reactivity06.removeR_uniq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.removeR_uniq

/-- info: 'SvelteReactivity.Pkg07Reactivity06.recon_uniq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.recon_uniq

/-- info: 'SvelteReactivity.Pkg07Reactivity06.removeDer_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.removeDer_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity06.removeR_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.removeR_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity06.dropRx_ex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.dropRx_ex

/-- info: 'SvelteReactivity.Pkg07Reactivity06.removeDer_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.removeDer_ex

/-- info: 'SvelteReactivity.Pkg07Reactivity06.removeR_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.removeR_ex

/-- info: 'SvelteReactivity.Pkg07Reactivity06.removes_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.removes_ex

/-- info: 'SvelteReactivity.Pkg07Reactivity06.addRx_ex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.addRx_ex

/-- info: 'SvelteReactivity.Pkg07Reactivity06.adds_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.adds_ex

/-- info: 'SvelteReactivity.Pkg07Reactivity06.setConn_ex' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.setConn_ex

/-- info: 'SvelteReactivity.Pkg07Reactivity06.recon_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.recon_ex

/-- info: 'SvelteReactivity.Pkg07Reactivity06.removeDer_conn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.removeDer_conn

/-- info: 'SvelteReactivity.Pkg07Reactivity06.removeR_conn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.removeR_conn

/-- info: 'SvelteReactivity.Pkg07Reactivity06.recon_conn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.recon_conn

/-- info: 'SvelteReactivity.Pkg07Reactivity06.mem_addNew' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.mem_addNew

/-- info: 'SvelteReactivity.Pkg07Reactivity06.mem_foldl_addNew' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.mem_foldl_addNew

/-- info: 'SvelteReactivity.Pkg07Reactivity06.mem_firsts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.mem_firsts

/-- info: 'SvelteReactivity.Pkg07Reactivity06.nodup_addNew' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.nodup_addNew

/-- info: 'SvelteReactivity.Pkg07Reactivity06.nodup_foldl_addNew' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.nodup_foldl_addNew

/-- info: 'SvelteReactivity.Pkg07Reactivity06.nodup_firsts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.nodup_firsts

/-- info: 'SvelteReactivity.Pkg07Reactivity06.prefix_foldl_addNew' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.prefix_foldl_addNew

/-- info: 'SvelteReactivity.Pkg07Reactivity06.firsts_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.firsts_split

/-- info: 'SvelteReactivity.Pkg07Reactivity06.lookup_isSome_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.lookup_isSome_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity06.sigs_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.sigs_record

/-- info: 'SvelteReactivity.Pkg07Reactivity06.runProg_firsts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.runProg_firsts

/-- info: 'SvelteReactivity.Pkg07Reactivity06.LinkStep.links' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.LinkStep.links

/-- info: 'SvelteReactivity.Pkg07Reactivity06.upd_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.upd_rel

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Tidy.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Tidy.same

/-- info: 'SvelteReactivity.Pkg07Reactivity06.LinkStep.tidy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.LinkStep.tidy

/-- info: 'SvelteReactivity.Pkg07Reactivity06.links_conn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.links_conn

/-- info: 'SvelteReactivity.Pkg07Reactivity06.sigs_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.sigs_nodup

/-- info: 'SvelteReactivity.Pkg07Reactivity06.commitDer_tidy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.commitDer_tidy

/-- info: 'SvelteReactivity.Pkg07Reactivity06.commitDer_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.commitDer_value

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Op.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Op.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Op.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Op.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Op.cur' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Op.cur

/-- info: 'SvelteReactivity.Pkg07Reactivity06.LinkStep.op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.LinkStep.op

/-- info: 'SvelteReactivity.Pkg07Reactivity06.commitDer_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.commitDer_op

/-- info: 'SvelteReactivity.Pkg07Reactivity06.upd_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.upd_op

/-- info: 'SvelteReactivity.Pkg07Reactivity06.getEff_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.getEff_op

/-- info: 'SvelteReactivity.Pkg07Reactivity06.getU_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.getU_op

/-- info: 'SvelteReactivity.Pkg07Reactivity06.get_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.get_op

/-- info: 'SvelteReactivity.Pkg07Reactivity06.checkDepsTop_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.checkDepsTop_op

/-- info: 'SvelteReactivity.Pkg07Reactivity06.linkEff_tidy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.linkEff_tidy

/-- info: 'SvelteReactivity.Pkg07Reactivity06.bring_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.bring_append

/-- info: 'SvelteReactivity.Pkg07Reactivity06.OK.status' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.OK.status

/-- info: 'SvelteReactivity.Pkg07Reactivity06.checkDepsTop_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.checkDepsTop_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity06.checkDeps_eq' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.checkDeps_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity06.bring_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.bring_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity06.checkAt_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.checkAt_split

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Op.differs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Op.differs

/-- info: 'SvelteReactivity.Pkg07Reactivity06.checkAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.checkAt_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity06.SrcStale.not_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.SrcStale.not_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity06.upd_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.upd_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity06.bring_evaluates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.bring_evaluates

/-- info: 'SvelteReactivity.Pkg07Reactivity06.UnQ.ofLinks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.UnQ.ofLinks

/-- info: 'SvelteReactivity.Pkg07Reactivity06.UnQ.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.UnQ.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity06.upd_unQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.upd_unQ

/-- info: 'SvelteReactivity.Pkg07Reactivity06.upd_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.upd_unread

/-- info: 'SvelteReactivity.Pkg07Reactivity06.bring_unQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.bring_unQ

/-- info: 'SvelteReactivity.Pkg07Reactivity06.RReach.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.RReach.mono

/-- info: 'SvelteReactivity.Pkg07Reactivity06.RReach.snoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.RReach.snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity06.raise_dirty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.raise_dirty

/-- info: 'SvelteReactivity.Pkg07Reactivity06.raise_clean' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.raise_clean

/-- info: 'SvelteReactivity.Pkg07Reactivity06.markRx_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.markRx_marked

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Status.ext'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Status.ext'

/-- info: 'SvelteReactivity.Pkg07Reactivity06.markStatus_dirty_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.markStatus_dirty_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity06.markStatus_clean_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.markStatus_clean_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Reach.cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Reach.cons

/-- info: 'SvelteReactivity.Pkg07Reactivity06.rreach_of_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.rreach_of_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity06.reach_of_rreach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.reach_of_rreach

/-- info: 'SvelteReactivity.Pkg07Reactivity06.rreach_of_affEff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.rreach_of_affEff

/-- info: 'SvelteReactivity.Pkg07Reactivity06.markR_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.markR_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Topo.of_good' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Topo.of_good

/-- info: 'SvelteReactivity.Pkg07Reactivity06.setR_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.setR_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity06.execEff_acc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.execEff_acc

/-- info: 'SvelteReactivity.Pkg07Reactivity06.commitVers_std' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.commitVers_std

/-- info: 'SvelteReactivity.Pkg07Reactivity06.runEff_deps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.runEff_deps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.runEff_firsts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.runEff_firsts

/-- info: 'SvelteReactivity.Pkg07Reactivity06.set_tidy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.set_tidy

/-- info: 'SvelteReactivity.Pkg07Reactivity06.set_life' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.set_life

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Core.set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Core.set

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Core.setBy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Core.setBy

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Core.op' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Core.op

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Core.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Core.same

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Core.link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Core.link

/-- info: 'SvelteReactivity.Pkg07Reactivity06.linkEff_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.linkEff_ver

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Known1.op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Known1.op

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Known1.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Known1.same

/-- info: 'SvelteReactivity.Pkg07Reactivity06.set_ver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.set_ver

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Known1.set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Known1.set

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Known1.setBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Known1.setBy

/-- info: 'SvelteReactivity.Pkg07Reactivity06.InRun.op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.InRun.op

/-- info: 'SvelteReactivity.Pkg07Reactivity06.execEff_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.execEff_known

/-- info: 'SvelteReactivity.Pkg07Reactivity06.steps7_status' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.steps7_status

/-- info: 'SvelteReactivity.Pkg07Reactivity06.runEff_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.runEff_known

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Path.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Path.one

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Path.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Path.append

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Good1.ofOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Good1.ofOp

/-- info: 'SvelteReactivity.Pkg07Reactivity06.isDirtyEff_known1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.isDirtyEff_known1

/-- info: 'SvelteReactivity.Pkg07Reactivity06.micro_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.micro_good

/-- info: 'SvelteReactivity.Pkg07Reactivity06.path_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.path_good

/-- info: 'SvelteReactivity.Pkg07Reactivity06.path_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.path_core

/-- info: 'SvelteReactivity.Pkg07Reactivity06.micro_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.micro_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Plain.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Plain.append

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Plain.checks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Plain.checks

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Steps.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Steps.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Steps.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Steps.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Steps.then' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Steps.then

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Steps.other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Steps.other

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Steps.foldl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Steps.foldl

/-- info: 'SvelteReactivity.Pkg07Reactivity06.set_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.set_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.runTd_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.runTd_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.runTeardown_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.runTeardown_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.destroyTail_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.destroyTail_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.destroy_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.destroy_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.destroyKids_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.destroyKids_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.boundaryUp_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.boundaryUp_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.invokeBoundary_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.invokeBoundary_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.exc_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.exc_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.handleError_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.handleError_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.why_keeps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.why_keeps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.NoRun.not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.NoRun.not

/-- info: 'SvelteReactivity.Pkg07Reactivity06.noRun_of_log' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.noRun_of_log

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Steps.noRun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Steps.noRun

/-- info: 'SvelteReactivity.Pkg07Reactivity06.runTd_log' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.runTd_log

/-- info: 'SvelteReactivity.Pkg07Reactivity06.runTeardown_log' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.runTeardown_log

/-- info: 'SvelteReactivity.Pkg07Reactivity06.destroy_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.destroy_log

/-- info: 'SvelteReactivity.Pkg07Reactivity06.before_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.before_log

/-- info: 'SvelteReactivity.Pkg07Reactivity06.runBody_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.runBody_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.runEffect_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.runEffect_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.InFlush.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.InFlush.append

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Plain.inFlush' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Plain.inFlush

/-- info: 'SvelteReactivity.Pkg07Reactivity06.visit_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.visit_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.visits_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.visits_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.pass_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.pass_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.commit_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.commit_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Steps.any' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Steps.any

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Steps.thenA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Steps.thenA

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Steps.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Steps.mono

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Steps.flush' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Steps.flush

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Steps.otherF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Steps.otherF

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Steps.thenF' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Steps.thenF

/-- info: 'SvelteReactivity.Pkg07Reactivity06.step_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.step_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.flushLoop_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.flushLoop_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.flush_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.flush_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.resumeRec_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.resumeRec_steps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.init_good1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.init_good1

/-- info: 'SvelteReactivity.Pkg07Reactivity06.reachable_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.reachable_path

/-- info: 'SvelteReactivity.Pkg07Reactivity06.reachable_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.reachable_good

/-- info: 'SvelteReactivity.Pkg07Reactivity06.reachable_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.reachable_core

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Met.path' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Met.path

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Met.of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Met.of_reachable

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Met.inside' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Met.inside

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Met.good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Met.good

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Met.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Met.core

/-- info: 'SvelteReactivity.Pkg07Reactivity06.get_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.get_dynamic

/-- info: 'SvelteReactivity.Pkg07Reactivity06.run_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.run_reads

/-- info: 'SvelteReactivity.Pkg07Reactivity06.get_dedupe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.get_dedupe

/-- info: 'SvelteReactivity.Pkg07Reactivity06.uses_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.uses_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity06.sched_grows' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.sched_grows

/-- info: 'SvelteReactivity.Pkg07Reactivity06.get_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.get_tracks

/-- info: 'SvelteReactivity.Pkg07Reactivity06.get_tracks_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.get_tracks_derived

/-- info: 'SvelteReactivity.Pkg07Reactivity06.write_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.write_exact

/-- info: 'SvelteReactivity.Pkg07Reactivity06.top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.top

/-- info: 'SvelteReactivity.Pkg07Reactivity06.maybe_dirty_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.maybe_dirty_check

/-- info: 'SvelteReactivity.Pkg07Reactivity06.maybe_dirty_check_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.maybe_dirty_check_derived

/-- info: 'SvelteReactivity.Pkg07Reactivity06.checkAt_inOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.checkAt_inOrder

/-- info: 'SvelteReactivity.Pkg07Reactivity06.check_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.check_order

/-- info: 'SvelteReactivity.Pkg07Reactivity06.check_order_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.check_order_derived

/-- info: 'SvelteReactivity.Pkg07Reactivity06.evaluated_by_dependents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.evaluated_by_dependents

/-- info: 'SvelteReactivity.Pkg07Reactivity06.evaluated_in_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.evaluated_in_order

/-- info: 'SvelteReactivity.Pkg07Reactivity06.NoReader.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.NoReader.congr

/-- info: 'SvelteReactivity.Pkg07Reactivity06.getEff_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.getEff_unread

/-- info: 'SvelteReactivity.Pkg07Reactivity06.getU_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.getU_unread

/-- info: 'SvelteReactivity.Pkg07Reactivity06.execEff_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.execEff_unread

/-- info: 'SvelteReactivity.Pkg07Reactivity06.runEff_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.runEff_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity06.micro_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.micro_unread

/-- info: 'SvelteReactivity.Pkg07Reactivity06.unread_not_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.unread_not_evaluated

/-- info: 'SvelteReactivity.Pkg07Reactivity06.derived_keeps_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.derived_keeps_version

/-- info: 'SvelteReactivity.Pkg07Reactivity06.unchanged_bring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.unchanged_bring

/-- info: 'SvelteReactivity.Pkg07Reactivity06.equality_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.equality_cutoff

/-- info: 'SvelteReactivity.Pkg07Reactivity06.write_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.write_cutoff

/-- info: 'SvelteReactivity.Pkg07Reactivity06.no_spurious_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.no_spurious_reruns

/-- info: 'SvelteReactivity.Pkg07Reactivity06.teardown_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.teardown_writes

/-- info: 'SvelteReactivity.Pkg07Reactivity06.execEff_vers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.execEff_vers

/-- info: 'SvelteReactivity.Pkg07Reactivity06.addVer_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.addVer_first

/-- info: 'SvelteReactivity.Pkg07Reactivity06.first_read_version' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.first_read_version

/-- info: 'SvelteReactivity.Pkg07Reactivity06.steps7_sched' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.steps7_sched

/-- info: 'SvelteReactivity.Pkg07Reactivity06.self_invalidation_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.self_invalidation_derived

/-- info: 'SvelteReactivity.Pkg07Reactivity06.self_write_ignored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.self_write_ignored

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Gr.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Gr.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Gr.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Gr.of_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Gr.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Gr.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Gr.head' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Gr.head

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Gr.head'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Gr.head'

/-- info: 'SvelteReactivity.Pkg07Reactivity06.passW_gr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.passW_gr

/-- info: 'SvelteReactivity.Pkg07Reactivity06.schedule_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.schedule_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity06.ensureBatch_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.ensureBatch_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity06.clearKids_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.clearKids_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity06.detach_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.detach_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity06.attach_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.attach_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity06.markDead_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.markDead_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity06.teardownE_stk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.teardownE_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity06.drainD_stk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.drainD_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity06.isDirtyE_stk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.isDirtyE_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity06.foldl_schedule_stk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.foldl_schedule_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity06.asgE_stk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.asgE_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity06.readE_gr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.readE_gr

/-- info: 'SvelteReactivity.Pkg07Reactivity06.setRq_gr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.setRq_gr

/-- info: 'SvelteReactivity.Pkg07Reactivity06.wr_gr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.wr_gr

/-- info: 'SvelteReactivity.Pkg07Reactivity06.startRun_stk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.startRun_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity06.commitRun_stk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.commitRun_stk

/-- info: 'SvelteReactivity.Pkg07Reactivity06.passW_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.passW_adds

/-- info: 'SvelteReactivity.Pkg07Reactivity06.not_root' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.not_root

/-- info: 'SvelteReactivity.Pkg07Reactivity06.tracks_keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.tracks_keep

/-- info: 'SvelteReactivity.Pkg07Reactivity06.exec_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.exec_step

/-- info: 'SvelteReactivity.Pkg07Reactivity06.go_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.go_ws

/-- info: 'SvelteReactivity.Pkg07Reactivity06.commit_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.commit_schedules

/-- info: 'SvelteReactivity.Pkg07Reactivity06.commit_dirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.commit_dirty

/-- info: 'SvelteReactivity.Pkg07Reactivity06.nested_write_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.nested_write_reruns

/-- info: 'SvelteReactivity.Pkg07Reactivity06.nested_write_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.nested_write_derived

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Examples.g_acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Examples.g_acyclic

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Examples.g_std' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Examples.g_std

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Examples.fl_reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Examples.fl_reachable

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Examples.reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Examples.reachable

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Examples.met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Examples.met

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Examples.noReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Examples.noReader

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Examples.unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Examples.unread

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Examples.self_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Examples.self_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Nested.g_acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Nested.g_acyclic

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Nested.st_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Nested.st_good

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Nested.wrote' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Nested.wrote

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Nested.reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Nested.reruns

/-- info: 'SvelteReactivity.Pkg07Reactivity06.micro_creates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.micro_creates

/-- info: 'SvelteReactivity.Pkg07Reactivity06.path_creates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.path_creates

/-- info: 'SvelteReactivity.Pkg07Reactivity06.path_resumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.path_resumed

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Linked.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Linked.keep

/-- info: 'SvelteReactivity.Pkg07Reactivity06.linkEff_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.linkEff_others

/-- info: 'SvelteReactivity.Pkg07Reactivity06.execEff_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.execEff_linked

/-- info: 'SvelteReactivity.Pkg07Reactivity06.runEff_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.runEff_linked

/-- info: 'SvelteReactivity.Pkg07Reactivity06.micro_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.micro_linked

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Met.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Met.linked

/-- info: 'SvelteReactivity.Pkg07Reactivity06.write_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.write_reaches

/-- info: 'SvelteReactivity.Pkg07Reactivity06.inFlush_why' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.inFlush_why

/-- info: 'SvelteReactivity.Pkg07Reactivity06.rerun_needs_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.rerun_needs_change

/-- info: 'SvelteReactivity.Pkg07Reactivity06.flush_no_spurious' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.flush_no_spurious

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Met.setOut' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Met.setOut

/-- info: 'SvelteReactivity.Pkg07Reactivity06.met_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.met_out

/-- info: 'SvelteReactivity.Pkg07Reactivity06.check_order_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.check_order_direct

/-- info: 'SvelteReactivity.Pkg07Reactivity06.lookupX_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.lookupX_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity06.sigs_recordX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.sigs_recordX

/-- info: 'SvelteReactivity.Pkg07Reactivity06.runX_firsts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.runX_firsts

/-- info: 'SvelteReactivity.Pkg07Reactivity06.derived_records' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.derived_records

/-- info: 'SvelteReactivity.Pkg07Reactivity06.derived_deps_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.derived_deps_ext

/-- info: 'SvelteReactivity.Pkg07Reactivity06.frs_top' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.frs_top

/-- info: 'SvelteReactivity.Pkg07Reactivity06.readE_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.readE_top

/-- info: 'SvelteReactivity.Pkg07Reactivity06.exec_trail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.exec_trail

/-- info: 'SvelteReactivity.Pkg07Reactivity06.commitRun_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.commitRun_deps

/-- info: 'SvelteReactivity.Pkg07Reactivity06.ext_run_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.ext_run_reads

/-- info: 'SvelteReactivity.Pkg07Reactivity06.reach_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.reach_stale

/-- info: 'SvelteReactivity.Pkg07Reactivity06.mem_foldl_schedule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.mem_foldl_schedule

/-- info: 'SvelteReactivity.Pkg07Reactivity06.ext_write_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.ext_write_tracks

/-- info: 'SvelteReactivity.Pkg07Reactivity06.Examples.reachOut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.Examples.reachOut

/-- info: 'SvelteReactivity.Pkg07Reactivity06.ExtExamples.g_acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.ExtExamples.g_acyclic

/-- info: 'SvelteReactivity.Pkg07Reactivity06.ExtExamples.st_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity06.ExtExamples.st_good
