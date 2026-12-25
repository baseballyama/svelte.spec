/-
  Annex D.1, package 05-derived-effects-06 (sec-effects, sec-effect-ordering, sec-effect-root): axiom
  audit of the theorems of `Pkg05DerivedEffects06*.lean`. Each `#guard_msgs` fails the build if a
  theorem depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. The checks of `Pkg05DerivedEffects06Examples.lean` are
  imported so that they are built.
-/
import SvelteReactivity.Pkg05DerivedEffects06Examples

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runTd_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runTd_exc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runTeardown_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runTeardown_exc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.destroy_exc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.destroy_exc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.destroyKids_exc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.destroyKids_exc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.boundaryUp_handled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.boundaryUp_handled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.boundaryUp_unhandled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.boundaryUp_unhandled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.raise_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.raise_handled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.raise_unhandled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.raise_unhandled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flushLoop_busy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flushLoop_busy

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.depth_thrown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.depth_thrown

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.depth_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.depth_handled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.hard_limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.hard_limit
/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.stop_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.stop_ok
/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flush_outcomes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flush_outcomes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Examples.tree_acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Examples.tree_acyclic

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Examples.tree_std' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Examples.tree_std

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Examples.tree_preorder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Examples.tree_preorder

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Examples.changed_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Examples.changed_reach

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Examples.forever_unhandled' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Examples.forever_unhandled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Examples.boundaries_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Examples.boundaries_handler

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.InFlush.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.InFlush.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.overLoop_inFlush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.overLoop_inFlush

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flushLoop_inFlush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flushLoop_inFlush

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flat_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flat_cons

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flat_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flat_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.foldl_visitC_segs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.foldl_visitC_segs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.foldl_visitC_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.foldl_visitC_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.InvR.userRunQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.InvR.userRunQ

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.mem_userRun_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.mem_userRun_kind

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.commit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.commit_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.step_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.step_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.raise_held' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.raise_held

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.raise_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.raise_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.InFlush.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.InFlush.inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flush_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flush_state

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flush_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flush_inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.reach_inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.step_tr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.step_tr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.reach_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.reach_life

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.foldl_wv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.foldl_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.foldl_wv'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.foldl_wv'

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.addRx_wv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.addRx_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.removeDer_wv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.removeDer_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.removeR_wv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.removeR_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.recon_wv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.recon_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.connGet_wv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.connGet_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runProg_wv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runProg_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.commitDer_wv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.commitDer_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.checkDeps_wv' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.checkDeps_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.upd_wv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.upd_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.checkDepsTop_wv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.checkDepsTop_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.getEff_wv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.getEff_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.getU_wv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.getU_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.linkEff_wv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.linkEff_wv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.EffKeep.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.EffKeep.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.touched_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.touched_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Sg.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Sg.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Sg.easy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Sg.easy

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Fr.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Fr.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Fr.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Fr.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Fr.weaken' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Fr.weaken

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Fr.close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Fr.close

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Fr.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Fr.same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.directEff_src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.directEff_src

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.set_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.set_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.setBy_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.setBy_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runTd_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runTd_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Calm.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Calm.nil

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Calm.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Calm.append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runTeardown_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runTeardown_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.destroyTail_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.destroyTail_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.foldl_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.foldl_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.destroy_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.destroy_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.destroyKids_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.destroyKids_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.boundaryUp_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.boundaryUp_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.invokeBoundary_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.invokeBoundary_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.fr_exc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.fr_exc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.handleError_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.handleError_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.execEff_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.execEff_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.scheduleEffect_fr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.scheduleEffect_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.selfInval_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.selfInval_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runEff_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runEff_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runBody_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runBody_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.fresh_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.fresh_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.isDirtyEff_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.isDirtyEff_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.getVar_exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.getVar_exec

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.variable_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.variable_deps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.readsProp_exec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.readsProp_exec

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.property_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.property_deps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.first_read_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.first_read_deps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.topRun_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.topRun_keeps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.writes_elsewhere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.writes_elsewhere

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.pset_written' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.pset_written

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.srcOf_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.srcOf_mem

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.srcOf_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.srcOf_ne

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.nodup_srcs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.nodup_srcs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.variable_not_scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.variable_not_scheduled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.property_scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.property_scheduled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.value_change_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.value_change_runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.new_object_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.new_object_runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.HRun.append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.HRun.append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.HRun.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.HRun.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.HRun.ofSame' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.HRun.ofSame

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.HPath.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.HPath.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.HRun.trans'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.HRun.trans'

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.HRun.pre' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.HRun.pre

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.HRun.post' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.HRun.post

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.foldLH_fst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.foldLH_fst

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.foldLH_hrun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.foldLH_hrun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runTdH_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runTdH_fst

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runTdH_hrun' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runTdH_hrun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runTeardownH_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runTeardownH_fst

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runTeardownH_hrun' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runTeardownH_hrun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.execEffW_hrun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.execEffW_hrun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runEffW_hrun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runEffW_hrun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.destroyTailH_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.destroyTailH_fst

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.destroyTailH_hrun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.destroyTailH_hrun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.destroyH_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.destroyH_eq

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.destroyH_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.destroyH_fst

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.destroyH_hrun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.destroyH_hrun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.destroyKidsH_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.destroyKidsH_fst

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.destroyKidsH_hrun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.destroyKidsH_hrun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runBodyH_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runBodyH_fst

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runBodyH_hrun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runBodyH_hrun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.boundaryUpH_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.boundaryUpH_both

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.invokeBoundaryH_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.invokeBoundaryH_both

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.handleErrorH_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.handleErrorH_both

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runEffectH_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runEffectH_eq

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runEffectH_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runEffectH_both

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.visitH_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.visitH_both

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.visitsH_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.visitsH_both

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Lv.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Lv.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.lv_effs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.lv_effs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.lv_oset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.lv_oset

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.markRun_effs'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.markRun_effs'

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.drainD_effs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.drainD_effs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.readE_effs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.readE_effs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.asgE_effs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.asgE_effs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.setRq_effs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.setRq_effs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.isDirtyE_effs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.isDirtyE_effs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.schedule_effs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.schedule_effs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.abortE_lv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.abortE_lv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.teardownE_lv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.teardownE_lv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.clearKids_lv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.clearKids_lv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.detach_lv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.detach_lv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.unlink_lv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.unlink_lv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.markDead_lv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.markDead_lv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.attach_lv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.attach_lv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.startRun_lv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.startRun_lv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.commitRun_lv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.commitRun_lv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.abruptRun_lv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.abruptRun_lv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.create_lv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.create_lv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.LiveRoot.step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.LiveRoot.step

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.LiveRoot.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.LiveRoot.of

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.root_survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.root_survives

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.settle_root' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.settle_root

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.root_survives_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.root_survives_ops

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.stale_runs_in_phase1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.stale_runs_in_phase1

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.nested_pre_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.nested_pre_first

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Ended.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Ended.append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Part.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Part.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.destroy_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.destroy_first

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Part.of_norun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Part.of_norun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Seg.run_created' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Seg.run_created

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.first_destroy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.first_destroy

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.visit_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.visit_part

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.foldl_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.foldl_part

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.same_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.same_part

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.visitC_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.visitC_part

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.step_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.step_part

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.raise_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.raise_part

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.overLoop_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.overLoop_part

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flushLoop_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flushLoop_part

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.raise_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.raise_grow

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.overLoop_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.overLoop_grow

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flushLoop_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flushLoop_grow

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.observed_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.observed_write

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Below.le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Below.le

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Below.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Below.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.below_or_siblings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.below_or_siblings

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.lt_iff_treeBefore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.lt_iff_treeBefore

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Fr.fe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Fr.fe

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Fe.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Fe.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Fe.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Fe.same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Fe.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Fe.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.pass_segs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.pass_segs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.commit_segs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.commit_segs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.step_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.step_round

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runs_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runs_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.mem_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.mem_runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.userRuns_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.userRuns_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Calm.runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Calm.runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Own.run_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Own.run_mem

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Seg.userRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Seg.userRuns

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.userRuns_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.userRuns_flat

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Round.runs1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Round.runs1

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Round.runs2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Round.runs2

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.range_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.range_lt

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.round_events' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.round_events

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.trav_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.trav_sorted

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.userRun_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.userRun_sorted

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.order_siblings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.order_siblings

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flat_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flat_split

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.order_pre_before_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.order_pre_before_user

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.created_not_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.created_not_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.step_heldDone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.step_heldDone

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.overLoop_fe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.overLoop_fe

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flushLoop_fe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flushLoop_fe

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.settled_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.settled_clean

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.scheduled_runs_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.scheduled_runs_later

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.set_newer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.set_newer

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.order_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.order_rounds

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Own.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Own.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Own.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Own.append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Own.of_calm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Own.of_calm

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Own.split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Own.split

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Kids.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Kids.append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Calm.kids' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Calm.kids

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runEffect_seg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runEffect_seg

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.checkDepsTop_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.checkDepsTop_true

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.visit_seg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.visit_seg

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.foldl_visit_segs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.foldl_visit_segs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.execEff_ws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.execEff_ws

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.selfInval_dirty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.selfInval_dirty

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.selfInval_exc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.selfInval_exc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runEff_normal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runEff_normal

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.steps7_frame' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.steps7_frame

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.self_write_dirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.self_write_dirty

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.tainted_effDep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.tainted_effDep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.pure_writer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.pure_writer_clean

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.visits_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.visits_rest

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.visits_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.visits_inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.runEffect_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.runEffect_after

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.beforeFn_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.beforeFn_inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.isDirtyEff_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.isDirtyEff_inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.self_invalidation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.self_invalidation

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.self_invalidation_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.self_invalidation_value

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.pure_writer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.pure_writer

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.recs_effs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.recs_effs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Recs.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Recs.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.recs_oset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.recs_oset

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.abortE_recs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.abortE_recs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.teardownE_recs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.teardownE_recs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.clearKids_recs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.clearKids_recs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.unlink_recs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.unlink_recs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.attach_recs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.attach_recs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.attach_ev' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.attach_ev

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.attach_sched' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.attach_sched

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.startRun_recs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.startRun_recs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.startRun_new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.startRun_new

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.topEff_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.topEff_map

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.commitRun_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.commitRun_stop

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.post_exc_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.post_exc_false

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.exec_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.exec_stops

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.spawn_runs_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.spawn_runs_now

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.spawn_user_waits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.spawn_user_waits

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Grow.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Grow.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.grow_recs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.grow_recs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.grow_oset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.grow_oset

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Keep.grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Keep.grow

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.commitRun_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.commitRun_grow

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.exec_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.exec_grow

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Started.post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Started.post

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.recs_ran' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.recs_ran

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Started.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Started.keep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.oset_ran' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.oset_ran

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.commitRun_started' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.commitRun_started

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.abruptRun_started' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.abruptRun_started

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.startRun_started' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.startRun_started

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.go_started' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.go_started

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.wrList_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.wrList_held

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.settle_started' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.settle_started

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.mreach_started' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.mreach_started

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.live_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.live_of

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.root_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.root_creates

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flush_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flush_starts

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.lastW_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.lastW_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.trueVal_vals' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.trueVal_vals

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.lastW_snoc_rd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.lastW_snoc_rd

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.lastW_snoc_tw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.lastW_snoc_tw

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.lastW_snoc_uw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.lastW_snoc_uw

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.HInv.steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.HInv.steps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.HRun.val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.HRun.val

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.HRun.prev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.HRun.prev

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.valueOf_view' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.valueOf_view

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.trav_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.trav_reads

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.commit_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.commit_reads

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.visitCH_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.visitCH_both

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.passW_hrun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.passW_hrun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.commitW_hrun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.commitW_hrun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.raiseW_hrun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.raiseW_hrun

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Sees.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Sees.append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.TH.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.TH.same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.stepW_sees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.stepW_sees

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.overLoopW_sees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.overLoopW_sees

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flushLoopW_sees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flushLoopW_sees

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.reach_anchor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.reach_anchor

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Anchor.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Anchor.inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.teardown_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.teardown_values

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.hist_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.hist_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.after_after' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.after_after

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.stepW_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.stepW_val

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.raiseW_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.raiseW_val

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.after_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.after_nil

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.overLoopW_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.overLoopW_val

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flushW_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flushW_val

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.lastW_mem_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.lastW_mem_none

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.sees_carried' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.sees_carried

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.sees_written' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.sees_written

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.teardown_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.teardown_write

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.acts_written_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.acts_written_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.AwayR.weaken' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.AwayR.weaken

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.AwayR.pure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.AwayR.pure

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.AwayR.throw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.AwayR.throw

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.AwayR.getH' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.AwayR.getH

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.AwayR.peekS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.AwayR.peekS

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.AwayR.setS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.AwayR.setS

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.AwayR.newSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.AwayR.newSrc

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.AwayR.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.AwayR.bind

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.out_src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.out_src

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_createProp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_createProp

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_checkMutation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_checkMutation

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_mkProxyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_mkProxyO

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_proxify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_proxify

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_bumpVersion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_bumpVersion

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_extendLen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_extendLen

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_toLen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_toLen

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_truncOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_truncOne

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_truncate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_truncate

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_psetTail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_psetTail

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_pset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_pset

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_vSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_vSet

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_vDelete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_vDelete

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_getVar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_getVar

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.away_not_scheduled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.away_not_scheduled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.variable_any_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.variable_any_write

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.variable_any_delete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.variable_any_delete

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.Part.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.Part.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.overStarts_inFlush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.overStarts_inFlush

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.flushStarts_inFlush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.flushStarts_inFlush

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.rounds_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.rounds_inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.root_user_effects_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.root_user_effects_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects06.teardown_writes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects06.teardown_writes
