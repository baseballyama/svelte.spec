/-
  Annex D.6 (SvelteRender): axiom audit of spread and forwarded event handlers with
  `stopPropagation()` (`SvelteRender/Rows1112SpreadStop.lean`; sec-annex-d-render-rows-1112-thr).
  Each `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx` (sec-annex-d-lean-checking).
-/
import SvelteRender.Rows1112SpreadStop

/-- info: 'SvelteRender.Rows1112Thr.wstep_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.wstep_src

/-- info: 'SvelteRender.Rows1112Thr.walk_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.walk_src

/-- info: 'SvelteRender.Rows1112Thr.ddelGo_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.ddelGo_src

/-- info: 'SvelteRender.Rows1112Thr.ddel_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.ddel_src

/-- info: 'SvelteRender.Rows1112Thr.invoke_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.invoke_src

/-- info: 'SvelteRender.Rows1112Thr.invokeNode_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.invokeNode_src

/-- info: 'SvelteRender.Rows1112Thr.log_src_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.log_src_any

/-- info: 'SvelteRender.Rows1112Thr.spread_calls_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.spread_calls_current

/-- info: 'SvelteRender.Rows1112Thr.forward_only_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Rows1112Thr.forward_only_current
