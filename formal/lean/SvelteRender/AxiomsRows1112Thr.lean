/-
  Annex D.6 (SvelteRender): axiom audit of the model of the whole log of a dispatch with
  `stopPropagation()`, `stopImmediatePropagation()` and handlers that throw
  (`SvelteRender/Rows1112Throw.lean`; sec-annex-d-render-rows-1112-thr). Each `#guard_msgs` fails
  the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx` (sec-annex-d-lean-checking).
-/
import SvelteRender.Rows1112Throw

/-- info: 'SvelteRender.Rows1112Thr.noStopX_stopsOf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.noStopX_stopsOf

/-- info: 'SvelteRender.Rows1112Thr.xext_log' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xext_log

/-- info: 'SvelteRender.Rows1112Thr.XS2.ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.XS2.ext

/-- info: 'SvelteRender.Rows1112Thr.XS.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.XS.refl

/-- info: 'SvelteRender.Rows1112Thr.XSP.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.XSP.refl

/-- info: 'SvelteRender.Rows1112Thr.XS.seq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.XS.seq

/-- info: 'SvelteRender.Rows1112Thr.XS.foldl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.XS.foldl

/-- info: 'SvelteRender.Rows1112Thr.imm_false_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.imm_false_of

/-- info: 'SvelteRender.Rows1112Thr.xcallL_xs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xcallL_xs

/-- info: 'SvelteRender.Rows1112Thr.xcallD_xs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xcallD_xs

/-- info: 'SvelteRender.Rows1112Thr.xwstep_xs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xwstep_xs

/-- info: 'SvelteRender.Rows1112Thr.xwalk_xs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xwalk_xs

/-- info: 'SvelteRender.Rows1112Thr.xfinish_ns' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xfinish_ns

/-- info: 'SvelteRender.Rows1112Thr.xfinish_log' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xfinish_log

/-- info: 'SvelteRender.Rows1112Thr.xddelGo_xs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xddelGo_xs

/-- info: 'SvelteRender.Rows1112Thr.xddel_xs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xddel_xs

/-- info: 'SvelteRender.Rows1112Thr.xmanagedBubble_xs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xmanagedBubble_xs

/-- info: 'SvelteRender.Rows1112Thr.xinvoke_xs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xinvoke_xs

/-- info: 'SvelteRender.Rows1112Thr.xlisteners_xs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xlisteners_xs

/-- info: 'SvelteRender.Rows1112Thr.xinvokeNode_xs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xinvokeNode_xs

/-- info: 'SvelteRender.Rows1112Thr.ns_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.ns_init

/-- info: 'SvelteRender.Rows1112Thr.xDispatch_xs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xDispatch_xs

/-- info: 'SvelteRender.Rows1112Thr.xsim_nostop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xsim_nostop

/-- info: 'SvelteRender.Rows1112Thr.XAt.refl'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.XAt.refl'

/-- info: 'SvelteRender.Rows1112Thr.XAt.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.XAt.trans

/-- info: 'SvelteRender.Rows1112Thr.xcallL_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xcallL_at

/-- info: 'SvelteRender.Rows1112Thr.xcallD_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xcallD_at

/-- info: 'SvelteRender.Rows1112Thr.xwstep_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xwstep_at

/-- info: 'SvelteRender.Rows1112Thr.xwalk_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xwalk_at

/-- info: 'SvelteRender.Rows1112Thr.xddelGo_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xddelGo_at

/-- info: 'SvelteRender.Rows1112Thr.xddel_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xddel_at

/-- info: 'SvelteRender.Rows1112Thr.xinvoke_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xinvoke_at

/-- info: 'SvelteRender.Rows1112Thr.xlisteners_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xlisteners_at

/-- info: 'SvelteRender.Rows1112Thr.xinvokeNode_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xinvokeNode_at

/-- info: 'SvelteRender.Rows1112Thr.xDispatch_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xDispatch_phases

/-- info: 'SvelteRender.Rows1112Thr.pfold_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.pfold_stopped

/-- info: 'SvelteRender.Rows1112Thr.pfold_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.pfold_ext

/-- info: 'SvelteRender.Rows1112Thr.pfold_confine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.pfold_confine

/-- info: 'SvelteRender.Rows1112Thr.after_stop_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.after_stop_local

/-- info: 'SvelteRender.Rows1112Thr.xwstep_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xwstep_eq

/-- info: 'SvelteRender.Rows1112Thr.xwalk_nst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xwalk_nst

/-- info: 'SvelteRender.Rows1112Thr.thrown_nil_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.thrown_nil_iff

/-- info: 'SvelteRender.Rows1112Thr.xddelGo_nst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xddelGo_nst

/-- info: 'SvelteRender.Rows1112Thr.xddel_nst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xddel_nst

/-- info: 'SvelteRender.Rows1112Thr.xcallL_nst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xcallL_nst

/-- info: 'SvelteRender.Rows1112Thr.xinvoke_nst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xinvoke_nst

/-- info: 'SvelteRender.Rows1112Thr.xlisteners_nst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xlisteners_nst

/-- info: 'SvelteRender.Rows1112Thr.xinvokeNode_nst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xinvokeNode_nst

/-- info: 'SvelteRender.Rows1112Thr.xfold_nst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xfold_nst

/-- info: 'SvelteRender.Rows1112Thr.xDispatch_tp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.xDispatch_tp

/-- info: 'SvelteRender.Rows1112Thr.tpinvoke_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.tpinvoke_cap

/-- info: 'SvelteRender.Rows1112Thr.tpnode_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.tpnode_cap

/-- info: 'SvelteRender.Rows1112Thr.tpinvoke_managed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.tpinvoke_managed

/-- info: 'SvelteRender.Rows1112Thr.tpinvoke_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.tpinvoke_native

/-- info: 'SvelteRender.Rows1112Thr.tpinvoke_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.tpinvoke_root

/-- info: 'SvelteRender.Rows1112Thr.walkCalls_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.walkCalls_idem

/-- info: 'SvelteRender.Rows1112Thr.tlis_after_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.tlis_after_log

/-- info: 'SvelteRender.Rows1112Thr.tlis_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.tlis_log

/-- info: 'SvelteRender.Rows1112Thr.tpnode_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.tpnode_log

/-- info: 'SvelteRender.Rows1112Thr.tbubble_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.tbubble_log

/-- info: 'SvelteRender.Rows1112Thr.talgo_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.talgo_log

/-- info: 'SvelteRender.Rows1112Thr.nostop_log_thr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.nostop_log_thr

/-- info: 'SvelteRender.Rows1112Thr.full_log_thr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.full_log_thr

/-- info: 'SvelteRender.Rows1112Thr.lisLogT_noThrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.lisLogT_noThrow

/-- info: 'SvelteRender.Rows1112Thr.rlogT_noThrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.rlogT_noThrow

/-- info: 'SvelteRender.Rows1112Thr.lisLogT_noManaged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.lisLogT_noManaged

/-- info: 'SvelteRender.Rows1112Thr.flatMap_congr'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.flatMap_congr'

/-- info: 'SvelteRender.Rows1112Thr.rlogT_noManaged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.rlogT_noManaged

/-- info: 'SvelteRender.Rows1112Thr.rlogT_eq_rlog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.rlogT_eq_rlog
