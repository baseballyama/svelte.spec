/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: axiom audit of the theorems of the package
  (sec-annex-d-guarantees).
-/
import SvelteSSR.Pkg18SsrHydration02HeadOrder
import SvelteSSR.Pkg18SsrHydration02Examples

/-- info: 'SvelteSSR.Pkg18SsrHydration02.throw_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.throw_closed

/-- info: 'SvelteSSR.Pkg18SsrHydration02.reg_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.reg_closed

/-- info: 'SvelteSSR.Pkg18SsrHydration02.cells_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.cells_closed

/-- info: 'SvelteSSR.Pkg18SsrHydration02.settled_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.settled_closed

/-- info: 'SvelteSSR.Pkg18SsrHydration02.count_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.count_closed

/-- info: 'SvelteSSR.Pkg18SsrHydration02.ctx_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.ctx_closed

/-- info: 'SvelteSSR.Pkg18SsrHydration02.TClosed.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.TClosed.closed

/-- info: 'SvelteSSR.Pkg18SsrHydration02.closed_rComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.closed_rComp

/-- info: 'SvelteSSR.Pkg18SsrHydration02.occF_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.occF_sorted

/-- info: 'SvelteSSR.Pkg18SsrHydration02.planF_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.planF_sorted

/-- info: 'SvelteSSR.Pkg18SsrHydration02.planF_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.planF_in

/-- info: 'SvelteSSR.Pkg18SsrHydration02.rFrag_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.rFrag_pl

/-- info: 'SvelteSSR.Pkg18SsrHydration02.rComp_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.rComp_pl

/-- info: 'SvelteSSR.Pkg18SsrHydration02.top_rComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.top_rComp

/-- info: 'SvelteSSR.Pkg18SsrHydration02.content_single_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.content_single_pass

/-- info: 'SvelteSSR.Pkg18SsrHydration02.content_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.content_counts

/-- info: 'SvelteSSR.Pkg18SsrHydration02.content_evals_rendered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.content_evals_rendered

/-- info: 'SvelteSSR.Pkg18SsrHydration02.planB_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.planB_first

/-- info: 'SvelteSSR.Pkg18SsrHydration02.planB_falsy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.planB_falsy

/-- info: 'SvelteSSR.Pkg18SsrHydration02.wb_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.wb_stable

/-- info: 'SvelteSSR.Pkg18SsrHydration02.settle_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.settle_spec

/-- info: 'SvelteSSR.Pkg18SsrHydration02.rComp_rerender' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.rComp_rerender

/-- info: 'SvelteSSR.Pkg18SsrHydration02.settle_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.settle_renders

/-- info: 'SvelteSSR.Pkg18SsrHydration02.instance_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.instance_renders

/-- info: 'SvelteSSR.Pkg18SsrHydration02.flight_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.flight_iff

/-- info: 'SvelteSSR.Pkg18SsrHydration02.content_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.content_throws

/-- info: 'SvelteSSR.Pkg18SsrHydration02.read_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.read_throws

/-- info: 'SvelteSSR.Pkg18SsrHydration02.await_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.await_rejects

/-- info: 'SvelteSSR.Pkg18SsrHydration02.content_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.content_ok

/-- info: 'SvelteSSR.Pkg18SsrHydration02.runCbs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.runCbs_spec

/-- info: 'SvelteSSR.Pkg18SsrHydration02.content_cbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.content_cbs

/-- info: 'SvelteSSR.Pkg18SsrHydration02.render_callbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.render_callbacks

/-- info: 'SvelteSSR.Pkg18SsrHydration02.render_failed_callbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.render_failed_callbacks

/-- info: 'SvelteSSR.Pkg18SsrHydration02.result_callback_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.result_callback_throws

/-- info: 'SvelteSSR.Pkg18SsrHydration02.runCbs_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.runCbs_runs

/-- info: 'SvelteSSR.Pkg18SsrHydration02.render_runs_callbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.render_runs_callbacks

/-- info: 'SvelteSSR.Pkg18SsrHydration02.content_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.content_ctx

/-- info: 'SvelteSSR.Pkg18SsrHydration02.ctx_results' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.ctx_results

/-- info: 'SvelteSSR.Pkg18SsrHydration02.context_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.context_visible

/-- info: 'SvelteSSR.Pkg18SsrHydration02.context_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.context_entry

/-- info: 'SvelteSSR.Pkg18SsrHydration02.context_added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.context_added

/-- info: 'SvelteSSR.Pkg18SsrHydration02.context_option_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.context_option_unchanged

/-- info: 'SvelteSSR.Pkg18SsrHydration02.rComp_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.rComp_rel

/-- info: 'SvelteSSR.Pkg18SsrHydration02.runCbs_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.runCbs_rel

/-- info: 'SvelteSSR.Pkg18SsrHydration02.render_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.render_independent

/-- info: 'SvelteSSR.Pkg18SsrHydration02.second_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.second_render

/-- info: 'SvelteSSR.Pkg18SsrHydration02.rComp_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.rComp_head

/-- info: 'SvelteSSR.Pkg18SsrHydration02.content_styles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.content_styles

/-- info: 'SvelteSSR.Pkg18SsrHydration02.head_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.head_empty

/-- info: 'SvelteSSR.Pkg18SsrHydration02.rFrag_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.rFrag_out

/-- info: 'SvelteSSR.Pkg18SsrHydration02.rNode_head_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.rNode_head_out

/-- info: 'SvelteSSR.Pkg18SsrHydration02.result_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.result_fixed

/-- info: 'SvelteSSR.Pkg18SsrHydration02.head_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.head_parts

/-- info: 'SvelteSSR.Pkg18SsrHydration02.parse_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.parse_top

/-- info: 'SvelteSSR.Pkg18SsrHydration02.head_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.head_order

/-- info: 'SvelteSSR.Pkg18SsrHydration02.run_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.run_settle

/-- info: 'SvelteSSR.Pkg18SsrHydration02.rComp_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.rComp_run

/-- info: 'SvelteSSR.Pkg18SsrHydration02.content_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.content_head

/-- info: 'SvelteSSR.Pkg18SsrHydration02.head_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration02.head_string
