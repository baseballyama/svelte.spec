/-
  Annex D.6 (SvelteRender), area rows-09-13-21: axiom audit of the shown content of the machine of
  removable units (`SvelteRender/Rows091321DocEnv.lean`, `SvelteRender/Rows091321Doc.lean`), of
  its connection to `render` and `update` (`SvelteRender/Rows091321DocRender.lean`) and of the
  theorems of sec-annex-d-render-motion-int and sec-annex-d-render-motion-live on the states that
  frames at their clock time reach (`SvelteRender/Rows091321FReach.lean`), and of the reuse of
  selected units (`SvelteRender/Rows091321DocReuse.lean`). Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx` (sec-annex-d-lean-checking).
  See sec-annex-d-render-rows-091321-doc.
-/
import SvelteRender.Rows091321DocRender
import SvelteRender.Rows091321FReach
import SvelteRender.Rows091321DocReuse

/-- info: 'SvelteRender.MotionU.Doc.abortOpt_env' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.abortOpt_env

/-- info: 'SvelteRender.MotionU.Doc.decr_env' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.decr_env

/-- info: 'SvelteRender.MotionU.Doc.finishRun_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.finishRun_env

/-- info: 'SvelteRender.MotionU.Doc.startRun_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.startRun_env

/-- info: 'SvelteRender.MotionU.Doc.getConfig_env' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.getConfig_env

/-- info: 'SvelteRender.MotionU.Doc.runTransition_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.runTransition_env

/-- info: 'SvelteRender.MotionU.Doc.transitionIn_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.transitionIn_env

/-- info: 'SvelteRender.MotionU.Doc.transitionOut_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.transitionOut_env

/-- info: 'SvelteRender.MotionU.Doc.foldl_env' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.foldl_env

/-- info: 'SvelteRender.MotionU.Doc.intros_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.intros_env

/-- info: 'SvelteRender.MotionU.Doc.newEl_env' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.newEl_env

/-- info: 'SvelteRender.MotionU.Doc.newMgrs_env' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.newMgrs_env

/-- info: 'SvelteRender.MotionU.Doc.instL_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.instL_env

/-- info: 'SvelteRender.MotionU.Doc.destroyEl_env' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.destroyEl_env

/-- info: 'SvelteRender.MotionU.Doc.destroyL_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.destroyL_env

/-- info: 'SvelteRender.MotionU.Doc.destroyU_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.destroyU_env

/-- info: 'SvelteRender.MotionU.Doc.pauseUnit_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.pauseUnit_env

/-- info: 'SvelteRender.MotionU.Doc.resumeUnit_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.resumeUnit_env

/-- info: 'SvelteRender.MotionU.Doc.foldlP_env' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.foldlP_env

/-- info: 'SvelteRender.MotionU.Doc.slotUpd_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.slotUpd_env

/-- info: 'SvelteRender.MotionU.Doc.applyAnimation_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.applyAnimation_env

/-- info: 'SvelteRender.MotionU.Doc.eachUpd_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.eachUpd_env

/-- info: 'SvelteRender.MotionU.Doc.sweepL_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.sweepL_env

/-- info: 'SvelteRender.MotionU.Doc.sweepU_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.sweepU_env

/-- info: 'SvelteRender.MotionU.Doc.sweep_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.sweep_env

/-- info: 'SvelteRender.MotionU.Doc.failCheck_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.failCheck_env

/-- info: 'SvelteRender.MotionU.Doc.settle_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.settle_env

/-- info: 'SvelteRender.MotionU.Doc.finish_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.finish_env

/-- info: 'SvelteRender.MotionU.Doc.stepAt_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.stepAt_env

/-- info: 'SvelteRender.MotionU.Doc.settleF_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.settleF_env

/-- info: 'SvelteRender.MotionU.Doc.tickRuns_env' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.tickRuns_env

/-- info: 'SvelteRender.MotionU.Doc.frameF_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.frameF_env

/-- info: 'SvelteRender.MotionU.Doc.frame_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.frame_env

/-- info: 'SvelteRender.MotionU.Doc.foldl_fl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.foldl_fl

/-- info: 'SvelteRender.MotionU.Doc.destroyEl_fl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.destroyEl_fl

/-- info: 'SvelteRender.MotionU.Doc.destroyL_fl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.destroyL_fl

/-- info: 'SvelteRender.MotionU.Doc.destroyU_fl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.destroyU_fl

/-- info: 'SvelteRender.MotionU.Doc.sweepL_fl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.sweepL_fl

/-- info: 'SvelteRender.MotionU.Doc.sweepU_fl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.sweepU_fl

/-- info: 'SvelteRender.MotionU.Doc.sweep_fl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.sweep_fl

/-- info: 'SvelteRender.MotionU.Doc.failCheck_fl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.failCheck_fl

/-- info: 'SvelteRender.MotionU.Doc.settle_fl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.settle_fl

/-- info: 'SvelteRender.MotionU.Doc.finish_fl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.finish_fl

/-- info: 'SvelteRender.MotionU.Doc.stepAt_fl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.stepAt_fl

/-- info: 'SvelteRender.MotionU.Doc.settleF_fl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.settleF_fl

/-- info: 'SvelteRender.MotionU.Doc.tickRuns_fl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.tickRuns_fl

/-- info: 'SvelteRender.MotionU.Doc.frameF_fl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.frameF_fl

/-- info: 'SvelteRender.MotionU.Doc.var_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.var_eq

/-- info: 'SvelteRender.MotionU.Doc.flat_doc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.flat_doc

/-- info: 'SvelteRender.MotionU.Doc.nodup_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.nodup_single

/-- info: 'SvelteRender.MotionU.Doc.keysND_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.keysND_sub

/-- info: 'SvelteRender.MotionU.Doc.instEach_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.instEach_facts

/-- info: 'SvelteRender.MotionU.Doc.instL_doc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.instL_doc

/-- info: 'SvelteRender.MotionU.Doc.removable_leaving' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.removable_leaving

/-- info: 'SvelteRender.MotionU.Doc.sweepU_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.sweepU_keys

/-- info: 'SvelteRender.MotionU.Doc.sweepL_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.sweepL_nil

/-- info: 'SvelteRender.MotionU.Doc.sweepL_el1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.sweepL_el1

/-- info: 'SvelteRender.MotionU.Doc.sweepL_el1'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.sweepL_el1'

/-- info: 'SvelteRender.MotionU.Doc.sweepL_doc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.sweepL_doc

/-- info: 'SvelteRender.MotionU.Doc.sweepL_kd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.sweepL_kd

/-- info: 'SvelteRender.MotionU.Doc.forall2_exists' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.forall2_exists

/-- info: 'SvelteRender.MotionU.Doc.fold_out' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.fold_out

/-- info: 'SvelteRender.MotionU.Doc.forall2_keys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.forall2_keys

/-- info: 'SvelteRender.MotionU.Doc.forall2_onU' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.forall2_onU

/-- info: 'SvelteRender.MotionU.Doc.forall2_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.forall2_mem

/-- info: 'SvelteRender.MotionU.Doc.filter_key_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.filter_key_single

/-- info: 'SvelteRender.MotionU.Doc.pauseUnit_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.pauseUnit_snd

/-- info: 'SvelteRender.MotionU.Doc.resumeUnit_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.resumeUnit_snd

/-- info: 'SvelteRender.MotionU.Doc.slotUpd_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.slotUpd_split

/-- info: 'SvelteRender.MotionU.Doc.slotUpd_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.slotUpd_doc

/-- info: 'SvelteRender.MotionU.Doc.eachUpd_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.eachUpd_split

/-- info: 'SvelteRender.MotionU.Doc.eS1_env' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.eS1_env

/-- info: 'SvelteRender.MotionU.Doc.eAn_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.eAn_env

/-- info: 'SvelteRender.MotionU.Doc.cStep_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.cStep_facts

/-- info: 'SvelteRender.MotionU.Doc.eachUpd_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.eachUpd_doc

/-- info: 'SvelteRender.MotionU.Doc.el_case' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.el_case

/-- info: 'SvelteRender.MotionU.Doc.slot_case' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.slot_case

/-- info: 'SvelteRender.MotionU.Doc.updL_ifb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.updL_ifb

/-- info: 'SvelteRender.MotionU.Doc.updL_keyb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.updL_keyb

/-- info: 'SvelteRender.MotionU.Doc.updL_each' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.updL_each

/-- info: 'SvelteRender.MotionU.Doc.flat_docT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.flat_docT

/-- info: 'SvelteRender.MotionU.Doc.flat_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.flat_keys

/-- info: 'SvelteRender.MotionU.Doc.dynUpd_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.dynUpd_doc

/-- info: 'SvelteRender.MotionU.Doc.updL_dyn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.updL_dyn

/-- info: 'SvelteRender.MotionU.Doc.updL_nested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.updL_nested

/-- info: 'SvelteRender.MotionU.Doc.updL_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.updL_doc

/-- info: 'SvelteRender.MotionU.Doc.good_sweep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.good_sweep

/-- info: 'SvelteRender.MotionU.Doc.good_of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.good_of_eq

/-- info: 'SvelteRender.MotionU.Doc.good_settle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.good_settle

/-- info: 'SvelteRender.MotionU.Doc.good_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.good_finish

/-- info: 'SvelteRender.MotionU.Doc.good_settleF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.good_settleF

/-- info: 'SvelteRender.MotionU.Doc.good_frameF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.good_frameF

/-- info: 'SvelteRender.MotionU.Doc.resolveL_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.resolveL_id

/-- info: 'SvelteRender.MotionU.Doc.kreach_freach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.kreach_freach

/-- info: 'SvelteRender.MotionU.Doc.kreach_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.kreach_doc

/-- info: 'SvelteRender.MotionU.Doc.doc_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.doc_proj

/-- info: 'SvelteRender.MotionU.Doc.kreach_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.kreach_proj

/-- info: 'SvelteRender.MotionU.Doc.toTL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.toTL_append

/-- info: 'SvelteRender.MotionU.Doc.toTL_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.toTL_flatten

/-- info: 'SvelteRender.MotionU.Doc.noDecl_trL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.noDecl_trL

/-- info: 'SvelteRender.MotionU.Doc.fragScope_trL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.fragScope_trL

/-- info: 'SvelteRender.MotionU.Doc.attrsOf_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.attrsOf_nil

/-- info: 'SvelteRender.MotionU.Doc.itemScopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.itemScopes

/-- info: 'SvelteRender.MotionU.Doc.mapR_const' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.mapR_const

/-- info: 'SvelteRender.MotionU.Doc.rList_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.rList_tr

/-- info: 'SvelteRender.MotionU.Doc.render_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.render_tr

/-- info: 'SvelteRender.MotionU.Doc.kreach_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.kreach_render

/-- info: 'SvelteRender.MotionU.Doc.kreach_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.kreach_update

/-- info: 'SvelteRender.MotionU.Doc.varsOK_ctx0' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.varsOK_ctx0

/-- info: 'SvelteRender.MotionU.Rows091321.freach_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_counts

/-- info: 'SvelteRender.MotionU.Rows091321.freach_done_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_done_quiet

/-- info: 'SvelteRender.MotionU.Rows091321.freach_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_failed

/-- info: 'SvelteRender.MotionU.Rows091321.freach_outro_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_outro_pending

/-- info: 'SvelteRender.MotionU.Rows091321.freach_finishRun_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_finishRun_closure

/-- info: 'SvelteRender.MotionU.Rows091321.freach_swept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_swept

/-- info: 'SvelteRender.MotionU.Rows091321.freach_branch_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_branch_gone

/-- info: 'SvelteRender.MotionU.Rows091321.freach_item_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_item_waits

/-- info: 'SvelteRender.MotionU.Rows091321.freach_pending_in_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_pending_in_tree

/-- info: 'SvelteRender.MotionU.Rows091321.freach_outro_in_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_outro_in_tree

/-- info: 'SvelteRender.MotionU.Rows091321.freach_tree_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_tree_live

/-- info: 'SvelteRender.MotionU.Rows091321.freach_pending_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_pending_pos

/-- info: 'SvelteRender.MotionU.Rows091321.freach_shown_no_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_shown_no_group

/-- info: 'SvelteRender.MotionU.Rows091321.freach_pending_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_pending_runs

/-- info: 'SvelteRender.MotionU.Doc.varsT_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.varsT_of_ok

/-- info: 'SvelteRender.MotionU.Doc.varsT_exT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.varsT_exT

/-- info: 'SvelteRender.MotionU.Doc.render_exT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.render_exT

/-- info: 'SvelteRender.MotionU.Doc.cStep_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.cStep_keep

/-- info: 'SvelteRender.MotionU.Doc.exists_of_fold' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.exists_of_fold

/-- info: 'SvelteRender.MotionU.Doc.slotUpd_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.slotUpd_reuse

/-- info: 'SvelteRender.MotionU.Doc.eachUpd_reuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.eachUpd_reuse

/-- info: 'SvelteRender.MotionU.Doc.updL_flat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.updL_flat

/-- info: 'SvelteRender.MotionU.Doc.eachUpd_reuse_flat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Doc.eachUpd_reuse_flat

/-- info: 'SvelteRender.MotionU.Rows091321.freach_group_leaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_group_leaving

/-- info: 'SvelteRender.MotionU.Rows091321.freach_item_waits_leaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_item_waits_leaving

/-- info: 'SvelteRender.MotionU.Rows091321.freach_group_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_group_running

/-- info: 'SvelteRender.MotionU.Rows091321.freach_flush_group_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.MotionU.Rows091321.freach_flush_group_removed
