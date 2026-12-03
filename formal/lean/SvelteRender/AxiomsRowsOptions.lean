/-
  Annex D.6 (SvelteRender): axiom audit of the theorems of SvelteRender/RowsOptions.lean and
  SvelteRender/RowsOptionsLower.lean (the
  compile options `namespace` and `preserveWhitespace`, sec-annex-d-render-rows-options). Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms.
  Every theorem of RowsOptions.lean and of RowsOptionsLower.lean is listed here, in the order of
  each file.
-/
import SvelteRender.RowsOptions
import SvelteRender.RowsOptionsLower

open SvelteCore SvelteRender SvelteRender.Rows

/-- info: 'SvelteRender.Rows.runOptions_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runOptions_eq

/-- info: 'SvelteRender.Rows.agrees_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms agrees_step

/-- info: 'SvelteRender.Rows.agrees_foldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms agrees_foldl

/-- info: 'SvelteRender.Rows.resolveRun_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolveRun_default

/-- info: 'SvelteRender.Rows.lowerComponentCo_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerComponentCo_default

/-- info: 'SvelteRender.Rows.resolveRun_ns_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolveRun_ns_record

/-- info: 'SvelteRender.Rows.resolveRun_ns_compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolveRun_ns_compile

/-- info: 'SvelteRender.Rows.resolveRun_pw_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolveRun_pw_record

/-- info: 'SvelteRender.Rows.resolveRun_pw_compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolveRun_pw_compile

/-! ## SvelteRender/RowsOptionsLower.lean -/

/-- info: 'SvelteRender.Rows.deep_trans' does not depend on any axioms -/
#guard_msgs in #print axioms deep_trans

/-- info: 'SvelteRender.Rows.deep_mono' does not depend on any axioms -/
#guard_msgs in #print axioms deep_mono

/-- info: 'SvelteRender.Rows.partIn_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms partIn_append

/-- info: 'SvelteRender.Rows.topIn_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms topIn_append

/-- info: 'SvelteRender.Rows.outText_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outText_append

/-- info: 'SvelteRender.Rows.topNs_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms topNs_append

/-- info: 'SvelteRender.Rows.outText_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outText_nil

/-- info: 'SvelteRender.Rows.topNs_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms topNs_nil

/-- info: 'SvelteRender.Rows.outText_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outText_single

/-- info: 'SvelteRender.Rows.topNs_single' depends on axioms: [propext] -/
#guard_msgs in #print axioms topNs_single

/-- info: 'SvelteRender.Rows.outText_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outText_leaf

/-- info: 'SvelteRender.Rows.topNs_leaf' depends on axioms: [propext] -/
#guard_msgs in #print axioms topNs_leaf

/-- info: 'SvelteRender.Rows.topNs_markup' depends on axioms: [propext] -/
#guard_msgs in #print axioms topNs_markup

/-- info: 'SvelteRender.Rows.tri_bind' does not depend on any axioms -/
#guard_msgs in #print axioms tri_bind

/-- info: 'SvelteRender.Rows.tri_pure' does not depend on any axioms -/
#guard_msgs in #print axioms tri_pure

/-- info: 'SvelteRender.Rows.tri_throw' does not depend on any axioms -/
#guard_msgs in #print axioms tri_throw

/-- info: 'SvelteRender.Rows.tri_lift' does not depend on any axioms -/
#guard_msgs in #print axioms tri_lift

/-- info: 'SvelteRender.Rows.tri_weaken' does not depend on any axioms -/
#guard_msgs in #print axioms tri_weaken

/-- info: 'SvelteRender.Rows.tri_forIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tri_forIn

/-- info: 'SvelteRender.Rows.tri_foldrM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tri_foldrM

/-- info: 'SvelteRender.Rows.tri_filterMapM_loop' does not depend on any axioms -/
#guard_msgs in #print axioms tri_filterMapM_loop

/-- info: 'SvelteRender.Rows.tri_filterMapM' does not depend on any axioms -/
#guard_msgs in #print axioms tri_filterMapM

/-- info: 'SvelteRender.Rows.inT_mem' does not depend on any axioms -/
#guard_msgs in #print axioms inT_mem

/-- info: 'SvelteRender.Rows.inT_child' does not depend on any axioms -/
#guard_msgs in #print axioms inT_child

/-- info: 'SvelteRender.Rows.inT_sub' does not depend on any axioms -/
#guard_msgs in #print axioms inT_sub

/-- info: 'SvelteRender.Rows.sInv_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sInv_alloc

/-- info: 'SvelteRender.Rows.tri_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tri_alloc

/-- info: 'SvelteRender.Rows.tri_register' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tri_register

/-- info: 'SvelteRender.Rows.tri_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tri_group

/-- info: 'SvelteRender.Rows.runsHyp_clean_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runsHyp_clean_pre

/-- info: 'SvelteRender.Rows.runsHyp_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runsHyp_clean

/-- info: 'SvelteRender.Rows.renders_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms renders_ok

/-- info: 'SvelteRender.Rows.condNodes_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms condNodes_ok

/-- info: 'SvelteRender.Rows.post_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms post_iff

/-- info: 'SvelteRender.Rows.facts_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_nil

/-- info: 'SvelteRender.Rows.facts_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_append

/-- info: 'SvelteRender.Rows.facts_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_cons

/-- info: 'SvelteRender.Rows.facts_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_block

/-- info: 'SvelteRender.Rows.facts_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_leaf

/-- info: 'SvelteRender.Rows.facts_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_element

/-- info: 'SvelteRender.Rows.facts_dyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_dyn

/-- info: 'SvelteRender.Rows.tri_then' does not depend on any axioms -/
#guard_msgs in #print axioms tri_then

/-- info: 'SvelteRender.Rows.tri_seq' does not depend on any axioms -/
#guard_msgs in #print axioms tri_seq

/-- info: 'SvelteRender.Rows.tri_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tri_post

/-- info: 'SvelteRender.Rows.tri_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tri_done

/-- info: 'SvelteRender.Rows.ctxOK_below' does not depend on any axioms -/
#guard_msgs in #print axioms ctxOK_below

/-- info: 'SvelteRender.Rows.ctxOK_resetC' does not depend on any axioms -/
#guard_msgs in #print axioms ctxOK_resetC

/-- info: 'SvelteRender.Rows.ctxOK_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ctxOK_inside

/-- info: 'SvelteRender.Rows.step_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_frag

/-- info: 'SvelteRender.Rows.step_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_decls

/-- info: 'SvelteRender.Rows.run_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_case

/-- info: 'SvelteRender.Rows.step_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_runs

/-- info: 'SvelteRender.Rows.step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_spec

/-- info: 'SvelteRender.Rows.step_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_node

/-- info: 'SvelteRender.Rows.lower_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lower_all

/-- info: 'SvelteRender.Rows.root_ctxOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms root_ctxOK

/-- info: 'SvelteRender.Rows.lowerCo_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerCo_post

/-- info: 'SvelteRender.Rows.lowerCo_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerCo_preserve

/-- info: 'SvelteRender.Rows.lowerCo_preserve_compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerCo_preserve_compile

/-- info: 'SvelteRender.Rows.lowerCo_namespace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerCo_namespace

/-- info: 'SvelteRender.Rows.lowerCo_namespace_compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerCo_namespace_compile

/-- info: 'SvelteRender.Rows.lower_namespace_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lower_namespace_render

/-- info: 'SvelteRender.Rows.lower_preserve_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lower_preserve_render
