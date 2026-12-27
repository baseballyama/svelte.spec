/-
  Annex D.12 (SvelteElements), package "01-source-text-12": the axioms of the theorems (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg01SourceText12Options
import SvelteElements.Pkg01SourceText12Parts
import SvelteElements.Pkg01SourceText12Css
import SvelteElements.Pkg01SourceText12DevCover

/-- info: 'SvelteElements.Pkg01SourceText12.exec_attrs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.exec_attrs

/-- info: 'SvelteElements.Pkg01SourceText12.exec_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.exec_node

/-- info: 'SvelteElements.Pkg01SourceText12.exec_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.exec_list

/-- info: 'SvelteElements.Pkg01SourceText12.mkTree_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.mkTree_plain

/-- info: 'SvelteElements.Pkg01SourceText12.mkHtml_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.mkHtml_ok

/-- info: 'SvelteElements.Pkg01SourceText12.skel_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.skel_plain

/-- info: 'SvelteElements.Pkg01SourceText12.mb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.mb

/-- info: 'SvelteElements.Pkg01SourceText12.parts_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.parts_mono

/-- info: 'SvelteElements.Pkg01SourceText12.ev_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.ev_mono

/-- info: 'SvelteElements.Pkg01SourceText12.html_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.html_extends

/-- info: 'SvelteElements.Pkg01SourceText12.tree_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.tree_extends

/-- info: 'SvelteElements.Pkg01SourceText12.id_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.id_tree

/-- info: 'SvelteElements.Pkg01SourceText12.tree_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.tree_id

/-- info: 'SvelteElements.Pkg01SourceText12.render_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.render_tree

/-- info: 'SvelteElements.Pkg01SourceText12.fragments_same_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.fragments_same_render

/-- info: 'SvelteElements.Pkg01SourceText12.renders_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.renders_mono

/-- info: 'SvelteElements.Pkg01SourceText12.fragments_same_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.fragments_same_run

/-- info: 'SvelteElements.Pkg01SourceText12.lowerS_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.lowerS_idem

/-- info: 'SvelteElements.Pkg01SourceText12.static_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.static_text

/-- info: 'SvelteElements.Pkg01SourceText12.runText_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.runText_eq

/-- info: 'SvelteElements.Pkg01SourceText12.run_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.run_shows

/-- info: 'SvelteElements.Pkg01SourceText12.rend_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.rend_part

/-- info: 'SvelteElements.Pkg01SourceText12.parts_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.parts_shows

/-- info: 'SvelteElements.Pkg01SourceText12.toks_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.toks_mark

/-- info: 'SvelteElements.Pkg01SourceText12.shows_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.shows_all

/-- info: 'SvelteElements.Pkg01SourceText12.id_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.id_shows

/-- info: 'SvelteElements.Pkg01SourceText12.render_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.render_shows

/-- info: 'SvelteElements.Pkg01SourceText12.toksL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.toksL_append

/-- info: 'SvelteElements.Pkg01SourceText12.toksL_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.toksL_pre

/-- info: 'SvelteElements.Pkg01SourceText12.free_chs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.free_chs

/-- info: 'SvelteElements.Pkg01SourceText12.quiet_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.quiet_one

/-- info: 'SvelteElements.Pkg01SourceText12.quiet_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.quiet_pre

/-- info: 'SvelteElements.Pkg01SourceText12.put_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.put_back

/-- info: 'SvelteElements.Pkg01SourceText12.no_texts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.no_texts

/-- info: 'SvelteElements.Pkg01SourceText12.kept_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.kept_quiet

/-- info: 'SvelteElements.Pkg01SourceText12.dropNl_text' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.dropNl_text

/-- info: 'SvelteElements.Pkg01SourceText12.lift_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.lift_clean

/-- info: 'SvelteElements.Pkg01SourceText12.good_below' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.good_below

/-- info: 'SvelteElements.Pkg01SourceText12.good_reset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.good_reset

/-- info: 'SvelteElements.Pkg01SourceText12.good_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.good_inside

/-- info: 'SvelteElements.Pkg01SourceText12.gs_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.gs_append

/-- info: 'SvelteElements.Pkg01SourceText12.gs_vb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.gs_vb

/-- info: 'SvelteElements.Pkg01SourceText12.gs_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.gs_group

/-- info: 'SvelteElements.Pkg01SourceText12.gs_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.gs_const

/-- info: 'SvelteElements.Pkg01SourceText12.gs_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.gs_frag

/-- info: 'SvelteElements.Pkg01SourceText12.gs_idx' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.gs_idx

/-- info: 'SvelteElements.Pkg01SourceText12.gs_each' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.gs_each

/-- info: 'SvelteElements.Pkg01SourceText12.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.lookup_mem

/-- info: 'SvelteElements.Pkg01SourceText12.gb_dflt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.gb_dflt

/-- info: 'SvelteElements.Pkg01SourceText12.gb_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.gb_prop

/-- info: 'SvelteElements.Pkg01SourceText12.gs_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.gs_comp

/-- info: 'SvelteElements.Pkg01SourceText12.gs_snips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.gs_snips

/-- info: 'SvelteElements.Pkg01SourceText12.good_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.good_root

/-- info: 'SvelteElements.Pkg01SourceText12.gp_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.gp_plan

/-- info: 'SvelteElements.Pkg01SourceText12.opt_form' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.opt_form

/-- info: 'SvelteElements.Pkg01SourceText12.noOpt_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noOpt_cons

/-- info: 'SvelteElements.Pkg01SourceText12.noOpt_step1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noOpt_step1

/-- info: 'SvelteElements.Pkg01SourceText12.noOpt_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noOpt_clean

/-- info: 'SvelteElements.Pkg01SourceText12.noOpt_snips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noOpt_snips

/-- info: 'SvelteElements.Pkg01SourceText12.noOpt_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noOpt_const

/-- info: 'SvelteElements.Pkg01SourceText12.noOpt_fragSc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noOpt_fragSc

/-- info: 'SvelteElements.Pkg01SourceText12.filter_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.filter_other

/-- info: 'SvelteElements.Pkg01SourceText12.filter_not' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.filter_not

/-- info: 'SvelteElements.Pkg01SourceText12.walk_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.walk_other

/-- info: 'SvelteElements.Pkg01SourceText12.top_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.top_other

/-- info: 'SvelteElements.Pkg01SourceText12.infer_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.infer_other

/-- info: 'SvelteElements.Pkg01SourceText12.noOpt_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noOpt_map

/-- info: 'SvelteElements.Pkg01SourceText12.noOpt_fragNs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noOpt_fragNs

/-- info: 'SvelteElements.Pkg01SourceText12.noOpt_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noOpt_part

/-- info: 'SvelteElements.Pkg01SourceText12.options_no_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.options_no_output

/-- info: 'SvelteElements.Pkg01SourceText12.options_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.options_only

/-- info: 'SvelteElements.Pkg01SourceText12.options_shows_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.options_shows_nothing

/-- info: 'SvelteElements.Pkg01SourceText12.ns_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.ns_short

/-- info: 'SvelteElements.Pkg01SourceText12.step_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.step_short

/-- info: 'SvelteElements.Pkg01SourceText12.optionAttrs_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.optionAttrs_short

/-- info: 'SvelteElements.Pkg01SourceText12.resolve_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.resolve_short

/-- info: 'SvelteElements.Pkg01SourceText12.noOpt_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noOpt_short

/-- info: 'SvelteElements.Pkg01SourceText12.namespace_uri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.namespace_uri

/-- info: 'SvelteElements.Pkg01SourceText12.namespace_uri_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.namespace_uri_run

/-- info: 'SvelteElements.Pkg01SourceText12.uri_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.uri_accepted

/-- info: 'SvelteElements.Pkg01SourceText12.known_compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.known_compile

/-- info: 'SvelteElements.Pkg01SourceText12.known_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.known_preserve

/-- info: 'SvelteElements.Pkg01SourceText12.walk_noElem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.walk_noElem

/-- info: 'SvelteElements.Pkg01SourceText12.top_noElem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.top_noElem

/-- info: 'SvelteElements.Pkg01SourceText12.ofM_toM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.ofM_toM

/-- info: 'SvelteElements.Pkg01SourceText12.noElem_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noElem_top

/-- info: 'SvelteElements.Pkg01SourceText12.root_undetermined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.root_undetermined

/-- info: 'SvelteElements.Pkg01SourceText12.block_undetermined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.block_undetermined

/-- info: 'SvelteElements.Pkg01SourceText12.leaves_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.leaves_free

/-- info: 'SvelteElements.Pkg01SourceText12.nnode_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.nnode_free

/-- info: 'SvelteElements.Pkg01SourceText12.top_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.top_some

/-- info: 'SvelteElements.Pkg01SourceText12.top_elem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.top_elem

/-- info: 'SvelteElements.Pkg01SourceText12.regular_unaffected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.regular_unaffected

/-- info: 'SvelteElements.Pkg01SourceText12.svg_math_unaffected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.svg_math_unaffected

/-- info: 'SvelteElements.Pkg01SourceText12.kids_unaffected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.kids_unaffected

/-- info: 'SvelteElements.Pkg01SourceText12.Marked.append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Marked.append

/-- info: 'SvelteElements.Pkg01SourceText12.marked_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.marked_refl

/-- info: 'SvelteElements.Pkg01SourceText12.dtoksL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.dtoksL_append

/-- info: 'SvelteElements.Pkg01SourceText12.srv_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.srv_marked

/-- info: 'SvelteElements.Pkg01SourceText12.srvL_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.srvL_marked

/-- info: 'SvelteElements.Pkg01SourceText12.okL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.okL_append

/-- info: 'SvelteElements.Pkg01SourceText12.okL_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.okL_pre

/-- info: 'SvelteElements.Pkg01SourceText12.okL_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.okL_mark

/-- info: 'SvelteElements.Pkg01SourceText12.unqn_qn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.unqn_qn

/-- info: 'SvelteElements.Pkg01SourceText12.okL_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.okL_parts

/-- info: 'SvelteElements.Pkg01SourceText12.ok_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.ok_all

/-- info: 'SvelteElements.Pkg01SourceText12.server_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.server_shows

/-- info: 'SvelteElements.Pkg01SourceText12.noCom_chs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noCom_chs

/-- info: 'SvelteElements.Pkg01SourceText12.noCom_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noCom_append

/-- info: 'SvelteElements.Pkg01SourceText12.noCom_wrap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noCom_wrap

/-- info: 'SvelteElements.Pkg01SourceText12.noCom_drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.noCom_drop

/-- info: 'SvelteElements.Pkg01SourceText12.no_comments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.no_comments

/-- info: 'SvelteElements.Pkg01SourceText12.no_comments_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.no_comments_nodes

/-- info: 'SvelteElements.Pkg01SourceText12.no_comments_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.no_comments_one

/-- info: 'SvelteElements.Pkg01SourceText12.no_comments_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.no_comments_parts

/-- info: 'SvelteElements.Pkg01SourceText12.comment_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.comment_shown

/-- info: 'SvelteElements.Pkg01SourceText12.text_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.text_shown

/-- info: 'SvelteElements.Pkg01SourceText12.nodes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.nodes_exact

/-- info: 'SvelteElements.Pkg01SourceText12.frag_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.frag_exact

/-- info: 'SvelteElements.Pkg01SourceText12.Css.comp_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Css.comp_get

/-- info: 'SvelteElements.Pkg01SourceText12.Css.css_injected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Css.css_injected

/-- info: 'SvelteElements.Pkg01SourceText12.Css.css_external' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Css.css_external

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.ite_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.ite_err

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.key_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.key_iff

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.err_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.err_iff

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.errors_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.errors_only

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.errors

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.warnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.warnings

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.Occurs.of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.Occurs.of

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_checkbox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_checkbox

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_methods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_methods

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_new

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_self

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_key

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_hydratable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_hydratable

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_clobbering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_clobbering

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_render

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_call

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_convert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_convert

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_rest

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_rune

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_store

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.o_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.o_this

/-- info: 'SvelteElements.Pkg01SourceText12.Dev.errors_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Dev.errors_covered

/-- info: 'SvelteElements.Pkg01SourceText12.node_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.node_shown

/-- info: 'SvelteElements.Pkg01SourceText12.part_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.part_nodes

/-- info: 'SvelteElements.Pkg01SourceText12.dyn_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.dyn_shown

/-- info: 'SvelteElements.Pkg01SourceText12.part_dyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.part_dyn

/-- info: 'SvelteElements.Pkg01SourceText12.root_dyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.root_dyn

/-- info: 'SvelteElements.Pkg01SourceText12.block_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.block_ctx

/-- info: 'SvelteElements.Pkg01SourceText12.comp_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.comp_ctx

/-- info: 'SvelteElements.Pkg01SourceText12.block_unaffected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.block_unaffected

/-- info: 'SvelteElements.Pkg01SourceText12.src_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.src_exact

/-- info: 'SvelteElements.Pkg01SourceText12.preserve_kid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.preserve_kid

/-- info: 'SvelteElements.Pkg01SourceText12.mem_dropNl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.mem_dropNl

/-- info: 'SvelteElements.Pkg01SourceText12.comment_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.comment_in

/-- info: 'SvelteElements.Pkg01SourceText12.part_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.part_shows

/-- info: 'SvelteElements.Pkg01SourceText12.head_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.head_shows

/-- info: 'SvelteElements.Pkg01SourceText12.Le.rfl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Le.rfl

/-- info: 'SvelteElements.Pkg01SourceText12.Le.model' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Le.model

/-- info: 'SvelteElements.Pkg01SourceText12.Le.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.Le.bind

/-- info: 'SvelteElements.Pkg01SourceText12.parts_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.parts_le

/-- info: 'SvelteElements.Pkg01SourceText12.ev_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.ev_le

/-- info: 'SvelteElements.Pkg01SourceText12.renders_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.renders_le

/-- info: 'SvelteElements.Pkg01SourceText12.mkParse_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.mkParse_model

/-- info: 'SvelteElements.Pkg01SourceText12.keeps_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.keeps_html

/-- info: 'SvelteElements.Pkg01SourceText12.keeps_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.keeps_tree

/-- info: 'SvelteElements.Pkg01SourceText12.chk_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.chk_keeps

/-- info: 'SvelteElements.Pkg01SourceText12.creators_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.creators_agree

/-- info: 'SvelteElements.Pkg01SourceText12.fragments_any_parser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.fragments_any_parser

/-- info: 'SvelteElements.Pkg01SourceText12.regItems_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg01SourceText12.regItems_ok
