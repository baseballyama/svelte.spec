/-
  Annex D.6 (SvelteRender): axiom audit of the modules `Pkg21StdlibMotion13*.lean`, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules is listed here.
-/
import SvelteRender.Pkg21StdlibMotion13Examples

/-- info: 'SvelteRender.Pkg21StdlibMotion13.low_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.low_mono

/-- info: 'SvelteRender.Pkg21StdlibMotion13.low_of_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.low_of_start

/-- info: 'SvelteRender.Pkg21StdlibMotion13.absStart_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.absStart_self

/-- info: 'SvelteRender.Pkg21StdlibMotion13.late_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.late_mono

/-- info: 'SvelteRender.Pkg21StdlibMotion13.late_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.late_congr

/-- info: 'SvelteRender.Pkg21StdlibMotion13.ddel_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.ddel_late

/-- info: 'SvelteRender.Pkg21StdlibMotion13.call_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.call_late

/-- info: 'SvelteRender.Pkg21StdlibMotion13.invokeI_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.invokeI_late

/-- info: 'SvelteRender.Pkg21StdlibMotion13.invokeNode_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.invokeNode_late

/-- info: 'SvelteRender.Pkg21StdlibMotion13.capture_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.capture_late

/-- info: 'SvelteRender.Pkg21StdlibMotion13.dispatch_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.dispatch_late

/-- info: 'SvelteRender.Pkg21StdlibMotion13.managed_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.managed_before

/-- info: 'SvelteRender.Pkg21StdlibMotion13.delegated_bubble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.delegated_bubble

/-- info: 'SvelteRender.Pkg21StdlibMotion13.stopped_same_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.stopped_same_node

/-- info: 'SvelteRender.Pkg21StdlibMotion13.stop_ancestors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.stop_ancestors

/-- info: 'SvelteRender.Pkg21StdlibMotion13.stop_ancestors_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.stop_ancestors_only

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wdstep_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wdstep_base

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wwalk_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wwalk_base

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wdgo_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wdgo_base

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wddel_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wddel_base

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wcallback_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wcallback_base

/-- info: 'SvelteRender.Pkg21StdlibMotion13.winvoke_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.winvoke_cases

/-- info: 'SvelteRender.Pkg21StdlibMotion13.winvoke_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.winvoke_base

/-- info: 'SvelteRender.Pkg21StdlibMotion13.foldInvoke_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.foldInvoke_base

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wnode_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wnode_base

/-- info: 'SvelteRender.Pkg21StdlibMotion13.nodeWith_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.nodeWith_congr

/-- info: 'SvelteRender.Pkg21StdlibMotion13.foldNodes_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.foldNodes_congr

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wnodes_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wnodes_base

/-- info: 'SvelteRender.Pkg21StdlibMotion13.walk_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.walk_with

/-- info: 'SvelteRender.Pkg21StdlibMotion13.ddel_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.ddel_with

/-- info: 'SvelteRender.Pkg21StdlibMotion13.invokeI_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.invokeI_with

/-- info: 'SvelteRender.Pkg21StdlibMotion13.invokeI_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.invokeI_other

/-- info: 'SvelteRender.Pkg21StdlibMotion13.fold_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.fold_other

/-- info: 'SvelteRender.Pkg21StdlibMotion13.forPhase_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.forPhase_other

/-- info: 'SvelteRender.Pkg21StdlibMotion13.run_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.run_static

/-- info: 'SvelteRender.Pkg21StdlibMotion13.addEventListener_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.addEventListener_ctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_ctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.off_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.off_ctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.acts_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.acts_ind

/-- info: 'SvelteRender.Pkg21StdlibMotion13.acts_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.acts_ctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.userCall_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.userCall_ctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.userCall_noctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.userCall_noctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.untracked_ind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.untracked_ind

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wwalk_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wwalk_ind

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wddel_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wddel_ind

/-- info: 'SvelteRender.Pkg21StdlibMotion13.winvoke_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.winvoke_ind

/-- info: 'SvelteRender.Pkg21StdlibMotion13.foldInvoke_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.foldInvoke_ind

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wnode_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wnode_ind

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wnodes_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wnodes_ind

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wrun_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wrun_ind

/-- info: 'SvelteRender.Pkg21StdlibMotion13.rel_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.rel_true

/-- info: 'SvelteRender.Pkg21StdlibMotion13.dropOnce_ctx' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.dropOnce_ctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wdgo_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wdgo_ctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wddel_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wddel_ctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wcallback_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wcallback_ctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.winvoke_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.winvoke_ctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wnodes_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wnodes_ctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wdispatch_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wdispatch_ctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.disp_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.disp_ctx

/-- info: 'SvelteRender.Pkg21StdlibMotion13.acts_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.acts_trace

/-- info: 'SvelteRender.Pkg21StdlibMotion13.userCall_ownOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.userCall_ownOK

/-- info: 'SvelteRender.Pkg21StdlibMotion13.ownOK_slack' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.ownOK_slack

/-- info: 'SvelteRender.Pkg21StdlibMotion13.dropOnce_trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.dropOnce_trace

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wrun_ownOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wrun_ownOK

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wdispatch_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wdispatch_good

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wdispatch_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wdispatch_ind

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Grow.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Grow.refl

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Grow.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Grow.trans

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Grow.of_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Grow.of_sub

/-- info: 'SvelteRender.Pkg21StdlibMotion13.mem_dropLis' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.mem_dropLis

/-- info: 'SvelteRender.Pkg21StdlibMotion13.step_listeners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.step_listeners

/-- info: 'SvelteRender.Pkg21StdlibMotion13.addEventListener_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.addEventListener_cases

/-- info: 'SvelteRender.Pkg21StdlibMotion13.addEventListener_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.addEventListener_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_next

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.off_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.off_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.abort_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.abort_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.dropOnce_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.dropOnce_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.present_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.present_iff

/-- info: 'SvelteRender.Pkg21StdlibMotion13.ownKind_uid' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.ownKind_uid

/-- info: 'SvelteRender.Pkg21StdlibMotion13.grow_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.grow_closed

/-- info: 'SvelteRender.Pkg21StdlibMotion13.disp_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.disp_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.acts_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.acts_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wddel_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wddel_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.rel_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.rel_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.disp_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.disp_ind

/-- info: 'SvelteRender.Pkg21StdlibMotion13.actsN_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.actsN_ind

/-- info: 'SvelteRender.Pkg21StdlibMotion13.mem_own' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.mem_own

/-- info: 'SvelteRender.Pkg21StdlibMotion13.uid_notRoot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.uid_notRoot

/-- info: 'SvelteRender.Pkg21StdlibMotion13.own_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.own_drop

/-- info: 'SvelteRender.Pkg21StdlibMotion13.own_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.own_add

/-- info: 'SvelteRender.Pkg21StdlibMotion13.filter_addRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.filter_addRoots

/-- info: 'SvelteRender.Pkg21StdlibMotion13.own_listen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.own_listen

/-- info: 'SvelteRender.Pkg21StdlibMotion13.own_register' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.own_register

/-- info: 'SvelteRender.Pkg21StdlibMotion13.own_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.own_tree

/-- info: 'SvelteRender.Pkg21StdlibMotion13.dinv_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.dinv_drop

/-- info: 'SvelteRender.Pkg21StdlibMotion13.LInv.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.LInv.sub

/-- info: 'SvelteRender.Pkg21StdlibMotion13.LInv.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.LInv.congr

/-- info: 'SvelteRender.Pkg21StdlibMotion13.LInv.drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.LInv.drop

/-- info: 'SvelteRender.Pkg21StdlibMotion13.LInv.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.LInv.add

/-- info: 'SvelteRender.Pkg21StdlibMotion13.dinv_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.dinv_add

/-- info: 'SvelteRender.Pkg21StdlibMotion13.LInv.addEventListener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.LInv.addEventListener

/-- info: 'SvelteRender.Pkg21StdlibMotion13.LInv.on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.LInv.on

/-- info: 'SvelteRender.Pkg21StdlibMotion13.LInv.off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.LInv.off

/-- info: 'SvelteRender.Pkg21StdlibMotion13.LInv.abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.LInv.abort

/-- info: 'SvelteRender.Pkg21StdlibMotion13.LInv.dropOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.LInv.dropOnce

/-- info: 'SvelteRender.Pkg21StdlibMotion13.gone_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.gone_iff

/-- info: 'SvelteRender.Pkg21StdlibMotion13.gone_dropOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.gone_dropOnce

/-- info: 'SvelteRender.Pkg21StdlibMotion13.mem_callsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.mem_callsOf

/-- info: 'SvelteRender.Pkg21StdlibMotion13.TInv.fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.TInv.fresh

/-- info: 'SvelteRender.Pkg21StdlibMotion13.ObsOK.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.ObsOK.mono

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Grow.regs_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Grow.regs_mem

/-- info: 'SvelteRender.Pkg21StdlibMotion13.TInv.grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.TInv.grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.TInv.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.TInv.push

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Good.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Good.mono

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Inv.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Inv.change

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Inv.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Inv.congr

/-- info: 'SvelteRender.Pkg21StdlibMotion13.addEventListener_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.addEventListener_trace

/-- info: 'SvelteRender.Pkg21StdlibMotion13.off_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.off_trace

/-- info: 'SvelteRender.Pkg21StdlibMotion13.dropOnce_done' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.dropOnce_done

/-- info: 'SvelteRender.Pkg21StdlibMotion13.ownKind_mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.ownKind_mem

/-- info: 'SvelteRender.Pkg21StdlibMotion13.inv_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.inv_closed

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Grow.of_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Grow.of_own

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Inv.tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Inv.tree

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Inv.runEffect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Inv.runEffect

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Inv.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Inv.step

/-- info: 'SvelteRender.Pkg21StdlibMotion13.inv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.inv_init

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Inv.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Inv.steps

/-- info: 'SvelteRender.Pkg21StdlibMotion13.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.reach_inv

/-- info: 'SvelteRender.Pkg21StdlibMotion13.runEffect_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.runEffect_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.step_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.step_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.steps_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.steps_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.acts_gets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.acts_gets

/-- info: 'SvelteRender.Pkg21StdlibMotion13.z_slack' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.z_slack

/-- info: 'SvelteRender.Pkg21StdlibMotion13.z_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.z_call

/-- info: 'SvelteRender.Pkg21StdlibMotion13.z_ddel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.z_ddel

/-- info: 'SvelteRender.Pkg21StdlibMotion13.disturbed_invoke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.disturbed_invoke

/-- info: 'SvelteRender.Pkg21StdlibMotion13.disturbed_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.disturbed_fold

/-- info: 'SvelteRender.Pkg21StdlibMotion13.z_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.z_other

/-- info: 'SvelteRender.Pkg21StdlibMotion13.z_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.z_self

/-- info: 'SvelteRender.Pkg21StdlibMotion13.z_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.z_others

/-- info: 'SvelteRender.Pkg21StdlibMotion13.calm_uniq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.calm_uniq

/-- info: 'SvelteRender.Pkg21StdlibMotion13.z_node_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.z_node_other

/-- info: 'SvelteRender.Pkg21StdlibMotion13.z_nodes_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.z_nodes_other

/-- info: 'SvelteRender.Pkg21StdlibMotion13.z_node_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.z_node_self

/-- info: 'SvelteRender.Pkg21StdlibMotion13.z_nodes_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.z_nodes_self

/-- info: 'SvelteRender.Pkg21StdlibMotion13.listener_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.listener_called

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_call

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_adds

/-- info: 'SvelteRender.Pkg21StdlibMotion13.disp_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.disp_done

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_called

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Tree.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Tree.trans

/-- info: 'SvelteRender.Pkg21StdlibMotion13.addEventListener_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.addEventListener_tree

/-- info: 'SvelteRender.Pkg21StdlibMotion13.tree_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.tree_closed

/-- info: 'SvelteRender.Pkg21StdlibMotion13.OtherOK.tree' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.OtherOK.tree

/-- info: 'SvelteRender.Pkg21StdlibMotion13.runEffect_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.runEffect_tree

/-- info: 'SvelteRender.Pkg21StdlibMotion13.OtherOK.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.OtherOK.step

/-- info: 'SvelteRender.Pkg21StdlibMotion13.reach_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.reach_other

/-- info: 'SvelteRender.Pkg21StdlibMotion13.other_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.other_path

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_called_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_called_other

/-- info: 'SvelteRender.Pkg21StdlibMotion13.dropLis_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.dropLis_none

/-- info: 'SvelteRender.Pkg21StdlibMotion13.off_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.off_gone

/-- info: 'SvelteRender.Pkg21StdlibMotion13.off_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.off_noop

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_remove

/-- info: 'SvelteRender.Pkg21StdlibMotion13.rest_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.rest_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.removed_during' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.removed_during

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_order

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_stop

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_stop_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_stop_only

/-- info: 'SvelteRender.Pkg21StdlibMotion13.nodeWith_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.nodeWith_keeps

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wnodes_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wnodes_keeps

/-- info: 'SvelteRender.Pkg21StdlibMotion13.wnode_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.wnode_of

/-- info: 'SvelteRender.Pkg21StdlibMotion13.own_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.own_grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_stop_excepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_stop_excepted

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_once

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_signal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_signal

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_signal_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_signal_aborted

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_passive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_passive

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_untracked

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_context

/-- info: 'SvelteRender.Pkg21StdlibMotion13.dispatch_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.dispatch_reads

/-- info: 'SvelteRender.Pkg21StdlibMotion13.acts_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.acts_append

/-- info: 'SvelteRender.Pkg21StdlibMotion13.acts_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.acts_reads

/-- info: 'SvelteRender.Pkg21StdlibMotion13.effect_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.effect_reads

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Examples.world_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Examples.world_reach

/-- info: 'SvelteRender.Pkg21StdlibMotion13.closed_invoke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.closed_invoke

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Closed.and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Closed.and

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Here.drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Here.drop

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Here.grow' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Here.grow

/-- info: 'SvelteRender.Pkg21StdlibMotion13.addEventListener_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.addEventListener_own

/-- info: 'SvelteRender.Pkg21StdlibMotion13.here_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.here_closed

/-- info: 'SvelteRender.Pkg21StdlibMotion13.Blocked.append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.Blocked.append

/-- info: 'SvelteRender.Pkg21StdlibMotion13.track_slack' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.track_slack

/-- info: 'SvelteRender.Pkg21StdlibMotion13.track_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.track_call

/-- info: 'SvelteRender.Pkg21StdlibMotion13.track_ddel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.track_ddel

/-- info: 'SvelteRender.Pkg21StdlibMotion13.track_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.track_other

/-- info: 'SvelteRender.Pkg21StdlibMotion13.track_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.track_self

/-- info: 'SvelteRender.Pkg21StdlibMotion13.ts_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.ts_other

/-- info: 'SvelteRender.Pkg21StdlibMotion13.ts_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.ts_others

/-- info: 'SvelteRender.Pkg21StdlibMotion13.ts_uniq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.ts_uniq

/-- info: 'SvelteRender.Pkg21StdlibMotion13.ts_nodes_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.ts_nodes_other

/-- info: 'SvelteRender.Pkg21StdlibMotion13.ts_node_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.ts_node_self

/-- info: 'SvelteRender.Pkg21StdlibMotion13.turned_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.turned_other

/-- info: 'SvelteRender.Pkg21StdlibMotion13.ts_nodes_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.ts_nodes_self

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_called_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_called_exact

/-- info: 'SvelteRender.Pkg21StdlibMotion13.managed_after_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.managed_after_inner

/-- info: 'SvelteRender.Pkg21StdlibMotion13.on_order_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg21StdlibMotion13.on_order_called
