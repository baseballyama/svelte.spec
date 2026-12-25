/-
  Annex D.1, package 07-reactivity-02 (sec-teardown-view, sec-teardownvalue): axiom audit of the
  theorems of `Pkg07Reactivity02*.lean`. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example
  `sorryAx`. The checks of `Pkg07Reactivity02Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg07Reactivity02Examples

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Own.unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Own.unique

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Own.grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Own.grow

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Own.new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Own.new

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Vers.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Vers.mono

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Vers.addDer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Vers.addDer

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Links.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Links.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Links.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Links.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Links.vers' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Links.vers

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Links.foldl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Links.foldl

/-- info: 'SvelteReactivity.Pkg07Reactivity02.addRx_links' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.addRx_links

/-- info: 'SvelteReactivity.Pkg07Reactivity02.dropRx_links' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.dropRx_links

/-- info: 'SvelteReactivity.Pkg07Reactivity02.setConn_links' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.setConn_links

/-- info: 'SvelteReactivity.Pkg07Reactivity02.disconnect_links' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.disconnect_links

/-- info: 'SvelteReactivity.Pkg07Reactivity02.removeDer_links' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.removeDer_links

/-- info: 'SvelteReactivity.Pkg07Reactivity02.removeR_links' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.removeR_links

/-- info: 'SvelteReactivity.Pkg07Reactivity02.recon_links' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.recon_links

/-- info: 'SvelteReactivity.Pkg07Reactivity02.mark_links' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.mark_links

/-- info: 'SvelteReactivity.Pkg07Reactivity02.VStep.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.VStep.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity02.VStep.ofLinks' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.VStep.ofLinks

/-- info: 'SvelteReactivity.Pkg07Reactivity02.connGet_vers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.connGet_vers

/-- info: 'SvelteReactivity.Pkg07Reactivity02.getBelow_vers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.getBelow_vers

/-- info: 'SvelteReactivity.Pkg07Reactivity02.runProg_vers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.runProg_vers

/-- info: 'SvelteReactivity.Pkg07Reactivity02.commitDer_vers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.commitDer_vers

/-- info: 'SvelteReactivity.Pkg07Reactivity02.checkDeps_vers' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.checkDeps_vers

/-- info: 'SvelteReactivity.Pkg07Reactivity02.isDirtyDer_vers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.isDirtyDer_vers

/-- info: 'SvelteReactivity.Pkg07Reactivity02.upd_vers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.upd_vers

/-- info: 'SvelteReactivity.Pkg07Reactivity02.getEff_vers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.getEff_vers

/-- info: 'SvelteReactivity.Pkg07Reactivity02.getU_vers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.getU_vers

/-- info: 'SvelteReactivity.Pkg07Reactivity02.get_vers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.get_vers

/-- info: 'SvelteReactivity.Pkg07Reactivity02.checkDepsTop_vers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.checkDepsTop_vers

/-- info: 'SvelteReactivity.Pkg07Reactivity02.kept_src' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.kept_src

/-- info: 'SvelteReactivity.Pkg07Reactivity02.set_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.set_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Known.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Known.of

/-- info: 'SvelteReactivity.Pkg07Reactivity02.tdw_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.tdw_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.getEff_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.getEff_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.getU_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.getU_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.get_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.get_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.isDirtyEff_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.isDirtyEff_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.linkEff_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.linkEff_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.init_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.init_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.tdDer_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.tdDer_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity02.evalIn_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.evalIn_fst

/-- info: 'SvelteReactivity.Pkg07Reactivity02.evalIn_snd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.evalIn_snd

/-- info: 'SvelteReactivity.Pkg07Reactivity02.tdSrc_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.tdSrc_fst

/-- info: 'SvelteReactivity.Pkg07Reactivity02.tdDer_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.tdDer_val

/-- info: 'SvelteReactivity.Pkg07Reactivity02.tdValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.tdValue_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity02.runTdA_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.runTdA_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity02.runTdA_records_nothing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.runTdA_records_nothing

/-- info: 'SvelteReactivity.Pkg07Reactivity02.FSame.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.FSame.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity02.fs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.fs

/-- info: 'SvelteReactivity.Pkg07Reactivity02.fresh_fs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.fresh_fs

/-- info: 'SvelteReactivity.Pkg07Reactivity02.isDirtyEff_fs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.isDirtyEff_fs

/-- info: 'SvelteReactivity.Pkg07Reactivity02.link_fs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.link_fs

/-- info: 'SvelteReactivity.Pkg07Reactivity02.selfInvalIf_fs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.selfInvalIf_fs

/-- info: 'SvelteReactivity.Pkg07Reactivity02.recheck_fs' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.recheck_fs

/-- info: 'SvelteReactivity.Pkg07Reactivity02.vals_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.vals_append

/-- info: 'SvelteReactivity.Pkg07Reactivity02.SRun.hrun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.SRun.hrun

/-- info: 'SvelteReactivity.Pkg07Reactivity02.SRun.append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.SRun.append

/-- info: 'SvelteReactivity.Pkg07Reactivity02.SRun.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.SRun.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity02.SRun.ofSame' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.SRun.ofSame

/-- info: 'SvelteReactivity.Pkg07Reactivity02.SPath.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.SPath.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity02.SRun.trans'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.SRun.trans'

/-- info: 'SvelteReactivity.Pkg07Reactivity02.SRun.pre' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.SRun.pre

/-- info: 'SvelteReactivity.Pkg07Reactivity02.SRun.post' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.SRun.post

/-- info: 'SvelteReactivity.Pkg07Reactivity02.foldLS_fst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.foldLS_fst

/-- info: 'SvelteReactivity.Pkg07Reactivity02.foldLS_srun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.foldLS_srun

/-- info: 'SvelteReactivity.Pkg07Reactivity02.runTdS_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.runTdS_fst

/-- info: 'SvelteReactivity.Pkg07Reactivity02.runTdS_srun' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.runTdS_srun

/-- info: 'SvelteReactivity.Pkg07Reactivity02.runTeardownS_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.runTeardownS_fst

/-- info: 'SvelteReactivity.Pkg07Reactivity02.runTeardownS_srun' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.runTeardownS_srun

/-- info: 'SvelteReactivity.Pkg07Reactivity02.execEffW_srun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.execEffW_srun

/-- info: 'SvelteReactivity.Pkg07Reactivity02.runEffW_srun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.runEffW_srun

/-- info: 'SvelteReactivity.Pkg07Reactivity02.destroyTailS_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.destroyTailS_fst

/-- info: 'SvelteReactivity.Pkg07Reactivity02.destroyTailS_srun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.destroyTailS_srun

/-- info: 'SvelteReactivity.Pkg07Reactivity02.destroyS_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.destroyS_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity02.destroyS_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.destroyS_fst

/-- info: 'SvelteReactivity.Pkg07Reactivity02.destroyS_srun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.destroyS_srun

/-- info: 'SvelteReactivity.Pkg07Reactivity02.destroyKidsS_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.destroyKidsS_fst

/-- info: 'SvelteReactivity.Pkg07Reactivity02.destroyKidsS_srun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.destroyKidsS_srun

/-- info: 'SvelteReactivity.Pkg07Reactivity02.runBodyS_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.runBodyS_fst

/-- info: 'SvelteReactivity.Pkg07Reactivity02.runBodyS_srun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.runBodyS_srun

/-- info: 'SvelteReactivity.Pkg07Reactivity02.boundaryUpS_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.boundaryUpS_both

/-- info: 'SvelteReactivity.Pkg07Reactivity02.invokeBoundaryS_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.invokeBoundaryS_both

/-- info: 'SvelteReactivity.Pkg07Reactivity02.handleErrorS_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.handleErrorS_both

/-- info: 'SvelteReactivity.Pkg07Reactivity02.runEffectS_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.runEffectS_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity02.runEffectS_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.runEffectS_both

/-- info: 'SvelteReactivity.Pkg07Reactivity02.visitS_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.visitS_both

/-- info: 'SvelteReactivity.Pkg07Reactivity02.visitsS_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.visitsS_both

/-- info: 'SvelteReactivity.Pkg07Reactivity02.commitStart_known' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.commitStart_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.prune_known' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.prune_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.flushStart_known' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.flushStart_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.visitCS_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.visitCS_both

/-- info: 'SvelteReactivity.Pkg07Reactivity02.passS_srun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.passS_srun

/-- info: 'SvelteReactivity.Pkg07Reactivity02.commitS_srun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.commitS_srun

/-- info: 'SvelteReactivity.Pkg07Reactivity02.raiseS_srun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.raiseS_srun

/-- info: 'SvelteReactivity.Pkg07Reactivity02.EndsAs.append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.EndsAs.append

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Fine.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Fine.append

/-- info: 'SvelteReactivity.Pkg07Reactivity02.stepT_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.stepT_fine

/-- info: 'SvelteReactivity.Pkg07Reactivity02.raise_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.raise_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.overLoopT_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.overLoopT_fine

/-- info: 'SvelteReactivity.Pkg07Reactivity02.flushLoopT_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.flushLoopT_fine

/-- info: 'SvelteReactivity.Pkg07Reactivity02.inFlush_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.inFlush_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.pauseRec_fs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.pauseRec_fs

/-- info: 'SvelteReactivity.Pkg07Reactivity02.resumeRec_fs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.resumeRec_fs

/-- info: 'SvelteReactivity.Pkg07Reactivity02.destroyTopS_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.destroyTopS_both

/-- info: 'SvelteReactivity.Pkg07Reactivity02.suspendS_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.suspendS_both

/-- info: 'SvelteReactivity.Pkg07Reactivity02.resumeOwnedS_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.resumeOwnedS_both

/-- info: 'SvelteReactivity.Pkg07Reactivity02.anchor_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.anchor_known

/-- info: 'SvelteReactivity.Pkg07Reactivity02.flush_state_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.flush_state_val

/-- info: 'SvelteReactivity.Pkg07Reactivity02.EndsAs.val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.EndsAs.val

/-- info: 'SvelteReactivity.Pkg07Reactivity02.flushT_sees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.flushT_sees

/-- info: 'SvelteReactivity.Pkg07Reactivity02.HRun.now' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.HRun.now

/-- info: 'SvelteReactivity.Pkg07Reactivity02.outside_sees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.outside_sees

/-- info: 'SvelteReactivity.Pkg07Reactivity02.foldl_trav' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.foldl_trav

/-- info: 'SvelteReactivity.Pkg07Reactivity02.batch_hist' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.batch_hist

/-- info: 'SvelteReactivity.Pkg07Reactivity02.batchAt_first' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.batchAt_first

/-- info: 'SvelteReactivity.Pkg07Reactivity02.batchAt_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.batchAt_later

/-- info: 'SvelteReactivity.Pkg07Reactivity02.batchAt_start' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.batchAt_start

/-- info: 'SvelteReactivity.Pkg07Reactivity02.lastW_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.lastW_none

/-- info: 'SvelteReactivity.Pkg07Reactivity02.lastW_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.lastW_some

/-- info: 'SvelteReactivity.Pkg07Reactivity02.not_td' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.not_td

/-- info: 'SvelteReactivity.Pkg07Reactivity02.not_eff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.not_eff

/-- info: 'SvelteReactivity.Pkg07Reactivity02.seenIn_start' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.seenIn_start

/-- info: 'SvelteReactivity.Pkg07Reactivity02.seenIn_td' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.seenIn_td

/-- info: 'SvelteReactivity.Pkg07Reactivity02.seenIn_eff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.seenIn_eff

/-- info: 'SvelteReactivity.Pkg07Reactivity02.seenIn_untouched' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.seenIn_untouched

/-- info: 'SvelteReactivity.Pkg07Reactivity02.sees_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.sees_at

/-- info: 'SvelteReactivity.Pkg07Reactivity02.reads_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.reads_exact

/-- info: 'SvelteReactivity.Pkg07Reactivity02.teardown_previous_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.teardown_previous_values

/-- info: 'SvelteReactivity.Pkg07Reactivity02.teardown_own_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.teardown_own_writes

/-- info: 'SvelteReactivity.Pkg07Reactivity02.teardown_write_now' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.teardown_write_now

/-- info: 'SvelteReactivity.Pkg07Reactivity02.teardown_view_batches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.teardown_view_batches

/-- info: 'SvelteReactivity.Pkg07Reactivity02.teardown_outside_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.teardown_outside_flush

/-- info: 'SvelteReactivity.Pkg07Reactivity02.teardown_sees_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.teardown_sees_pending

/-- info: 'SvelteReactivity.Pkg07Reactivity02.teardown_view_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.teardown_view_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Examples.two_acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Examples.two_acyclic

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Examples.two_std' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Examples.two_std

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Examples.pending_anchor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Examples.pending_anchor

/-- info: 'SvelteReactivity.Pkg07Reactivity02.Examples.pending_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.Examples.pending_changes

/-- info: 'SvelteReactivity.Pkg07Reactivity02.batchAt_hist' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.batchAt_hist

/-- info: 'SvelteReactivity.Pkg07Reactivity02.seenIn_viewIs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.seenIn_viewIs

/-- info: 'SvelteReactivity.Pkg07Reactivity02.ViewIs.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.ViewIs.unique

/-- info: 'SvelteReactivity.Pkg07Reactivity02.teardown_outside_creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.teardown_outside_creation

/-- info: 'SvelteReactivity.Pkg07Reactivity02.destroyed_in_traversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.destroyed_in_traversal

/-- info: 'SvelteReactivity.Pkg07Reactivity02.destroyed_in_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity02.destroyed_in_commit
