/-
  Annex D.6 (SvelteRender): axiom audit of the package 02-markup-12, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules of the package in this library is listed.
-/
import SvelteRender.Pkg02Markup12
import SvelteRender.Pkg02Markup12Paths
import SvelteRender.Pkg02Markup12Dom
import SvelteRender.Pkg02Markup12Reqs
import SvelteRender.Pkg02Markup12Examples
import SvelteRender.Pkg02Markup12Runs

/-- info: 'SvelteRender.Pkg02Markup12.ws_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.ws_all

/-- info: 'SvelteRender.Pkg02Markup12.trimStart_ws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.trimStart_ws

/-- info: 'SvelteRender.Pkg02Markup12.trimEnd_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.trimEnd_all

/-- info: 'SvelteRender.Pkg02Markup12.trimEnd_solid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.trimEnd_solid

/-- info: 'SvelteRender.Pkg02Markup12.endsWs_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.endsWs_append

/-- info: 'SvelteRender.Pkg02Markup12.endsWs_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.endsWs_all

/-- info: 'SvelteRender.Pkg02Markup12.startsWs_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.startsWs_all

/-- info: 'SvelteRender.Pkg02Markup12.split_exists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.split_exists

/-- info: 'SvelteRender.Pkg02Markup12.pside_isExpr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.pside_isExpr

/-- info: 'SvelteRender.Pkg02Markup12.pside_text' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.pside_text

/-- info: 'SvelteRender.Pkg02Markup12.fixStart_solid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.fixStart_solid

/-- info: 'SvelteRender.Pkg02Markup12.fixEnd_solid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.fixEnd_solid

/-- info: 'SvelteRender.Pkg02Markup12.fix_value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.fix_value

/-- info: 'SvelteRender.Pkg02Markup12.proj_text_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.proj_text_iff

/-- info: 'SvelteRender.Pkg02Markup12.pside_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.pside_proj

/-- info: 'SvelteRender.Pkg02Markup12.step5_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.step5_split

/-- info: 'SvelteRender.Pkg02Markup12.step5_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.step5_other

/-- info: 'SvelteRender.Pkg02Markup12.wsOnly_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.wsOnly_text

/-- info: 'SvelteRender.Pkg02Markup12.lead_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.lead_all

/-- info: 'SvelteRender.Pkg02Markup12.lead_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.lead_anchor

/-- info: 'SvelteRender.Pkg02Markup12.nside_setText' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.nside_setText

/-- info: 'SvelteRender.Pkg02Markup12.lead_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.lead_last

/-- info: 'SvelteRender.Pkg02Markup12.trail_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.trail_all

/-- info: 'SvelteRender.Pkg02Markup12.trail_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.trail_ne

/-- info: 'SvelteRender.Pkg02Markup12.trail_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.trail_anchor

/-- info: 'SvelteRender.Pkg02Markup12.trail_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.trail_head

/-- info: 'SvelteRender.Pkg02Markup12.trail_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.trail_text

/-- info: 'SvelteRender.Pkg02Markup12.lead_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.lead_text

/-- info: 'SvelteRender.Pkg02Markup12.trimStart_solid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.trimStart_solid

/-- info: 'SvelteRender.Pkg02Markup12.trimEnd_core' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.trimEnd_core

/-- info: 'SvelteRender.Pkg02Markup12.solid_not_ws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.solid_not_ws

/-- info: 'SvelteRender.Pkg02Markup12.solid_ws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.solid_ws

/-- info: 'SvelteRender.Pkg02Markup12.split_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.split_unique

/-- info: 'SvelteRender.Pkg02Markup12.value_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.value_of

/-- info: 'SvelteRender.Pkg02Markup12.pside_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.pside_none

/-- info: 'SvelteRender.Pkg02Markup12.all_getLast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.all_getLast

/-- info: 'SvelteRender.Pkg02Markup12.before_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.before_last

/-- info: 'SvelteRender.Pkg02Markup12.behind_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.behind_head

/-- info: 'SvelteRender.Pkg02Markup12.clean_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.clean_text

/-- info: 'SvelteRender.Pkg02Markup12.trail_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.trail_end

/-- info: 'SvelteRender.Pkg02Markup12.clean_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.clean_last

/-- info: 'SvelteRender.Pkg02Markup12.step1_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.step1_text

/-- info: 'SvelteRender.Pkg02Markup12.clean_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.clean_preserved

/-- info: 'SvelteRender.Pkg02Markup12.clean_newline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.clean_newline

/-- info: 'SvelteRender.Pkg02Markup12.reg_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.reg_true

/-- info: 'SvelteRender.Pkg02Markup12.reg_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.reg_false

/-- info: 'SvelteRender.Pkg02Markup12.opt_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.opt_false

/-- info: 'SvelteRender.Pkg02Markup12.child_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.child_ctx

/-- info: 'SvelteRender.Pkg02Markup12.below_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.below_preserve

/-- info: 'SvelteRender.Pkg02Markup12.below_inText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.below_inText

/-- info: 'SvelteRender.Pkg02Markup12.below_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.below_parent

/-- info: 'SvelteRender.Pkg02Markup12.In.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.In.mono

/-- info: 'SvelteRender.Pkg02Markup12.run_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.run_bind

/-- info: 'SvelteRender.Pkg02Markup12.run_pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.run_pure

/-- info: 'SvelteRender.Pkg02Markup12.run_throw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.run_throw

/-- info: 'SvelteRender.Pkg02Markup12.run_lift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.run_lift

/-- info: 'SvelteRender.Pkg02Markup12.run_weaken' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.run_weaken

/-- info: 'SvelteRender.Pkg02Markup12.run_alloc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.run_alloc

/-- info: 'SvelteRender.Pkg02Markup12.run_register' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.run_register

/-- info: 'SvelteRender.Pkg02Markup12.run_group' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.run_group

/-- info: 'SvelteRender.Pkg02Markup12.run_foldrM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.run_foldrM

/-- info: 'SvelteRender.Pkg02Markup12.Under.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.Under.mono

/-- info: 'SvelteRender.Pkg02Markup12.every_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.every_child

/-- info: 'SvelteRender.Pkg02Markup12.every_snip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.every_snip

/-- info: 'SvelteRender.Pkg02Markup12.child_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.child_below

/-- info: 'SvelteRender.Pkg02Markup12.child_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.child_kept

/-- info: 'SvelteRender.Pkg02Markup12.q_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.q_frag

/-- info: 'SvelteRender.Pkg02Markup12.q_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.q_decls

/-- info: 'SvelteRender.Pkg02Markup12.q_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.q_spec

/-- info: 'SvelteRender.Pkg02Markup12.under_expr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.under_expr

/-- info: 'SvelteRender.Pkg02Markup12.dropWhile_drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.dropWhile_drop

/-- info: 'SvelteRender.Pkg02Markup12.q_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.q_run

/-- info: 'SvelteRender.Pkg02Markup12.q_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.q_runs

/-- info: 'SvelteRender.Pkg02Markup12.under_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.under_block

/-- info: 'SvelteRender.Pkg02Markup12.q_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.q_node

/-- info: 'SvelteRender.Pkg02Markup12.lower_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.lower_every

/-- info: 'SvelteRender.Pkg02Markup12.decls_aside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.decls_aside

/-- info: 'SvelteRender.Pkg02Markup12.specials_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.specials_run

/-- info: 'SvelteRender.Pkg02Markup12.specials_aside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.specials_aside

/-- info: 'SvelteRender.Pkg02Markup12.lowered_laid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.lowered_laid

/-- info: 'SvelteRender.Pkg02Markup12.stripL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.stripL_append

/-- info: 'SvelteRender.Pkg02Markup12.aside_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.aside_none

/-- info: 'SvelteRender.Pkg02Markup12.takeWhile_congr' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.takeWhile_congr

/-- info: 'SvelteRender.Pkg02Markup12.run_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.run_pieces

/-- info: 'SvelteRender.Pkg02Markup12.runs_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.runs_pieces

/-- info: 'SvelteRender.Pkg02Markup12.laid_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.laid_dom

/-- info: 'SvelteRender.Pkg02Markup12.partsOf_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.partsOf_append

/-- info: 'SvelteRender.Pkg02Markup12.pieces_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.pieces_at

/-- info: 'SvelteRender.Pkg02Markup12.text_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.text_dom

/-- info: 'SvelteRender.Pkg02Markup12.run_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.run_all

/-- info: 'SvelteRender.Pkg02Markup12.body_laid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.body_laid

/-- info: 'SvelteRender.Pkg02Markup12.every_fragment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.every_fragment

/-- info: 'SvelteRender.Pkg02Markup12.put_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.put_self

/-- info: 'SvelteRender.Pkg02Markup12.step1_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.step1_placed

/-- info: 'SvelteRender.Pkg02Markup12.placed_texts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.placed_texts

/-- info: 'SvelteRender.Pkg02Markup12.frag_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.frag_ctx

/-- info: 'SvelteRender.Pkg02Markup12.cleaned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.cleaned_eq

/-- info: 'SvelteRender.Pkg02Markup12.text_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.text_value

/-- info: 'SvelteRender.Pkg02Markup12.solid_kept' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.solid_kept

/-- info: 'SvelteRender.Pkg02Markup12.side_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.side_before

/-- info: 'SvelteRender.Pkg02Markup12.side_behind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.side_behind

/-- info: 'SvelteRender.Pkg02Markup12.other_not_text' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.other_not_text

/-- info: 'SvelteRender.Pkg02Markup12.expr_not_text' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.expr_not_text

/-- info: 'SvelteRender.Pkg02Markup12.ws_edge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.ws_edge

/-- info: 'SvelteRender.Pkg02Markup12.trim_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.trim_edges

/-- info: 'SvelteRender.Pkg02Markup12.collapse_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.collapse_between

/-- info: 'SvelteRender.Pkg02Markup12.interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.interior

/-- info: 'SvelteRender.Pkg02Markup12.removable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.removable

/-- info: 'SvelteRender.Pkg02Markup12.svg_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.svg_text

/-- info: 'SvelteRender.Pkg02Markup12.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.kept

/-- info: 'SvelteRender.Pkg02Markup12.pre_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.pre_kept

/-- info: 'SvelteRender.Pkg02Markup12.pre_newline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.pre_newline

/-- info: 'SvelteRender.Pkg02Markup12.pre_newline_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.pre_newline_value

/-- info: 'SvelteRender.Pkg02Markup12.preserve_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.preserve_option

/-- info: 'SvelteRender.Pkg02Markup12.preserve_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.preserve_component

/-- info: 'SvelteRender.Pkg02Markup12.strips_svg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.strips_svg

/-- info: 'SvelteRender.Pkg02Markup12.strips_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.strips_html

/-- info: 'SvelteRender.Pkg02Markup12.Examples.prog_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.Examples.prog_ok

/-- info: 'SvelteRender.Pkg02Markup12.Examples.frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.Examples.frag

/-- info: 'SvelteRender.Pkg02Markup12.Examples.solid_a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.Examples.solid_a

/-- info: 'SvelteRender.Pkg02Markup12.Examples.ws_sp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.Examples.ws_sp

/-- info: 'SvelteRender.Pkg02Markup12.Examples.ws_nl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.Examples.ws_nl

/-- info: 'SvelteRender.Pkg02Markup12.ws_space' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.ws_space

/-- info: 'SvelteRender.Pkg02Markup12.fixEnd_space' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.fixEnd_space

/-- info: 'SvelteRender.Pkg02Markup12.fix_blank' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.fix_blank

/-- info: 'SvelteRender.Pkg02Markup12.fixStart_after' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.fixStart_after

/-- info: 'SvelteRender.Pkg02Markup12.notWs_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.notWs_all

/-- info: 'SvelteRender.Pkg02Markup12.notText_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.notText_all

/-- info: 'SvelteRender.Pkg02Markup12.expr_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.expr_side

/-- info: 'SvelteRender.Pkg02Markup12.clean_blank_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.clean_blank_text

/-- info: 'SvelteRender.Pkg02Markup12.clean_text_blank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.clean_text_blank

/-- info: 'SvelteRender.Pkg02Markup12.collapse_blank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.collapse_blank

/-- info: 'SvelteRender.Pkg02Markup12.collapse_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup12.collapse_comment
