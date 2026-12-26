/-
  Annex D.8 (SvelteStyle), work package 17-styling-09: axiom audit (sec-annex-d-lean-checking).
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed.
-/
import SvelteStyle.Pkg17Styling09Examples

/-- info: 'SvelteStyle.Pkg17Styling09.scopeI_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.scopeI_append

/-- info: 'SvelteStyle.Pkg17Styling09.splice_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.splice_append

/-- info: 'SvelteStyle.Pkg17Styling09.scopeI_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.scopeI_splice

/-- info: 'SvelteStyle.Pkg17Styling09.kfItems_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kfItems_append

/-- info: 'SvelteStyle.Pkg17Styling09.kfItems_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kfItems_splice

/-- info: 'SvelteStyle.Pkg17Styling09.localKf_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.localKf_append

/-- info: 'SvelteStyle.Pkg17Styling09.localKf_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.localKf_splice

/-- info: 'SvelteStyle.Pkg17Styling09.afterBlock_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.afterBlock_append

/-- info: 'SvelteStyle.Pkg17Styling09.afterBlock_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.afterBlock_splice

/-- info: 'SvelteStyle.Pkg17Styling09.envOf_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.envOf_splice

/-- info: 'SvelteStyle.Pkg17Styling09.marks_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.marks_assoc

/-- info: 'SvelteStyle.Pkg17Styling09.marks_nil' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.marks_nil

/-- info: 'SvelteStyle.Pkg17Styling09.prune_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.prune_append

/-- info: 'SvelteStyle.Pkg17Styling09.prune_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.prune_splice

/-- info: 'SvelteStyle.Pkg17Styling09.cost_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cost_append

/-- info: 'SvelteStyle.Pkg17Styling09.cost_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cost_splice

/-- info: 'SvelteStyle.Pkg17Styling09.occ_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.occ_append

/-- info: 'SvelteStyle.Pkg17Styling09.occ_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.occ_splice

/-- info: 'SvelteStyle.Pkg17Styling09.pruneU_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.pruneU_splice

/-- info: 'SvelteStyle.Pkg17Styling09.wItems_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.wItems_append

/-- info: 'SvelteStyle.Pkg17Styling09.wItems_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.wItems_splice

/-- info: 'SvelteStyle.Pkg17Styling09.at_as_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.at_as_top

/-- info: 'SvelteStyle.Pkg17Styling09.erase_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.erase_append

/-- info: 'SvelteStyle.Pkg17Styling09.erase_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.erase_scope

/-- info: 'SvelteStyle.Pkg17Styling09.rest_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.rest_kept

/-- info: 'SvelteStyle.Pkg17Styling09.noStmt_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.noStmt_append

/-- info: 'SvelteStyle.Pkg17Styling09.scopeI_noStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.scopeI_noStmt

/-- info: 'SvelteStyle.Pkg17Styling09.kfItems_noStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kfItems_noStmt

/-- info: 'SvelteStyle.Pkg17Styling09.localKf_noStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.localKf_noStmt

/-- info: 'SvelteStyle.Pkg17Styling09.afterBlock_noStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.afterBlock_noStmt

/-- info: 'SvelteStyle.Pkg17Styling09.prune_noStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.prune_noStmt

/-- info: 'SvelteStyle.Pkg17Styling09.cost_noStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cost_noStmt

/-- info: 'SvelteStyle.Pkg17Styling09.occ_noStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.occ_noStmt

/-- info: 'SvelteStyle.Pkg17Styling09.statement_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.statement_at

/-- info: 'SvelteStyle.Pkg17Styling09.lower_keyframes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.lower_keyframes

/-- info: 'SvelteStyle.Pkg17Styling09.isKeyframes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.isKeyframes_iff

/-- info: 'SvelteStyle.Pkg17Styling09.isAnimationProp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.isAnimationProp_iff

/-- info: 'SvelteStyle.Pkg17Styling09.kfText_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kfText_all

/-- info: 'SvelteStyle.Pkg17Styling09.marks_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.marks_rewrite

/-- info: 'SvelteStyle.Pkg17Styling09.value_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.value_tokens

/-- info: 'SvelteStyle.Pkg17Styling09.value_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.value_unknown

/-- info: 'SvelteStyle.Pkg17Styling09.atsCss_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.atsCss_append

/-- info: 'SvelteStyle.Pkg17Styling09.lone_isGlobal' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.lone_isGlobal

/-- info: 'SvelteStyle.Pkg17Styling09.kfs_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kfs_scope

/-- info: 'SvelteStyle.Pkg17Styling09.kfs_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kfs_eff

/-- info: 'SvelteStyle.Pkg17Styling09.kf_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kf_mem

/-- info: 'SvelteStyle.Pkg17Styling09.kept_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kept_local

/-- info: 'SvelteStyle.Pkg17Styling09.mem_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.mem_local

/-- info: 'SvelteStyle.Pkg17Styling09.animValues_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.animValues_append

/-- info: 'SvelteStyle.Pkg17Styling09.anim_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.anim_scope

/-- info: 'SvelteStyle.Pkg17Styling09.anim_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.anim_eff

/-- info: 'SvelteStyle.Pkg17Styling09.conditional_not_kf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.conditional_not_kf

/-- info: 'SvelteStyle.Pkg17Styling09.readable_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.readable_prefix

/-- info: 'SvelteStyle.Pkg17Styling09.readable_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.readable_reference

/-- info: 'SvelteStyle.Pkg17Styling09.readable_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.readable_words

/-- info: 'SvelteStyle.Pkg17Styling09.anim_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.anim_tokens

/-- info: 'SvelteStyle.Pkg17Styling09.kf_reference_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kf_reference_local

/-- info: 'SvelteStyle.Pkg17Styling09.kf_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kf_reference

/-- info: 'SvelteStyle.Pkg17Styling09.kf_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kf_unknown

/-- info: 'SvelteStyle.Pkg17Styling09.kf_unknown_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kf_unknown_value

/-- info: 'SvelteStyle.Pkg17Styling09.kf_global_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kf_global_block

/-- info: 'SvelteStyle.Pkg17Styling09.kf_vendor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kf_vendor

/-- info: 'SvelteStyle.Pkg17Styling09.occ_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.occ_ids

/-- info: 'SvelteStyle.Pkg17Styling09.occItems_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.occItems_ids

/-- info: 'SvelteStyle.Pkg17Styling09.cxIds_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cxIds_rule

/-- info: 'SvelteStyle.Pkg17Styling09.cxIds_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cxIds_at

/-- info: 'SvelteStyle.Pkg17Styling09.kfIds_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kfIds_sub

/-- info: 'SvelteStyle.Pkg17Styling09.wItems_cxIds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.wItems_cxIds

/-- info: 'SvelteStyle.Pkg17Styling09.w_not_kf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.w_not_kf

/-- info: 'SvelteStyle.Pkg17Styling09.outer_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.outer_append

/-- info: 'SvelteStyle.Pkg17Styling09.loneUsed_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.loneUsed_of

/-- info: 'SvelteStyle.Pkg17Styling09.lone_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.lone_marks

/-- info: 'SvelteStyle.Pkg17Styling09.outer_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.outer_scope

/-- info: 'SvelteStyle.Pkg17Styling09.outer_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.outer_kept

/-- info: 'SvelteStyle.Pkg17Styling09.kf_exempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kf_exempt

/-- info: 'SvelteStyle.Pkg17Styling09.occ_al' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.occ_al

/-- info: 'SvelteStyle.Pkg17Styling09.cxIds_rule'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cxIds_rule'

/-- info: 'SvelteStyle.Pkg17Styling09.argIds_al' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.argIds_al

/-- info: 'SvelteStyle.Pkg17Styling09.argIdsR_al' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.argIdsR_al

/-- info: 'SvelteStyle.Pkg17Styling09.argIdsS_al' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.argIdsS_al

/-- info: 'SvelteStyle.Pkg17Styling09.argIdsSs_al' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.argIdsSs_al

/-- info: 'SvelteStyle.Pkg17Styling09.ex_al' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.ex_al

/-- info: 'SvelteStyle.Pkg17Styling09.exR_al' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.exR_al

/-- info: 'SvelteStyle.Pkg17Styling09.exS_al' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.exS_al

/-- info: 'SvelteStyle.Pkg17Styling09.exSs_al' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.exSs_al

/-- info: 'SvelteStyle.Pkg17Styling09.apart_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.apart_L

/-- info: 'SvelteStyle.Pkg17Styling09.apart_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.apart_R

/-- info: 'SvelteStyle.Pkg17Styling09.apart_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.apart_S

/-- info: 'SvelteStyle.Pkg17Styling09.apart_Ss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.apart_Ss

/-- info: 'SvelteStyle.Pkg17Styling09.cutL_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutL_same

/-- info: 'SvelteStyle.Pkg17Styling09.cutR_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutR_same

/-- info: 'SvelteStyle.Pkg17Styling09.cutS_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutS_same

/-- info: 'SvelteStyle.Pkg17Styling09.cutSs_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutSs_same

/-- info: 'SvelteStyle.Pkg17Styling09.cutSs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutSs_map

/-- info: 'SvelteStyle.Pkg17Styling09.cutR_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutR_map

/-- info: 'SvelteStyle.Pkg17Styling09.cutL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutL_append

/-- info: 'SvelteStyle.Pkg17Styling09.cutL_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutL_ids

/-- info: 'SvelteStyle.Pkg17Styling09.whole_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.whole_ex

/-- info: 'SvelteStyle.Pkg17Styling09.view_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.view_cut

/-- info: 'SvelteStyle.Pkg17Styling09.flat_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.flat_cut

/-- info: 'SvelteStyle.Pkg17Styling09.addTo_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.addTo_cut

/-- info: 'SvelteStyle.Pkg17Styling09.whole_arg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.whole_arg

/-- info: 'SvelteStyle.Pkg17Styling09.cutR_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutR_append

/-- info: 'SvelteStyle.Pkg17Styling09.cutR_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutR_reverse

/-- info: 'SvelteStyle.Pkg17Styling09.putS_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.putS_cut

/-- info: 'SvelteStyle.Pkg17Styling09.foldS_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.foldS_cut

/-- info: 'SvelteStyle.Pkg17Styling09.cutR_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutR_isEmpty

/-- info: 'SvelteStyle.Pkg17Styling09.cutSs_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutSs_isEmpty

/-- info: 'SvelteStyle.Pkg17Styling09.putRel_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.putRel_cut

/-- info: 'SvelteStyle.Pkg17Styling09.isPseudo_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.isPseudo_cut

/-- info: 'SvelteStyle.Pkg17Styling09.cut_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cut_named

/-- info: 'SvelteStyle.Pkg17Styling09.mod_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.mod_cut

/-- info: 'SvelteStyle.Pkg17Styling09.addScope_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.addScope_cut

/-- info: 'SvelteStyle.Pkg17Styling09.addScope_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.addScope_whole

/-- info: 'SvelteStyle.Pkg17Styling09.scS_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.scS_whole

/-- info: 'SvelteStyle.Pkg17Styling09.scSs_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.scSs_whole

/-- info: 'SvelteStyle.Pkg17Styling09.lone_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.lone_cut

/-- info: 'SvelteStyle.Pkg17Styling09.scS_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.scS_cut

/-- info: 'SvelteStyle.Pkg17Styling09.scL_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.scL_cut

/-- info: 'SvelteStyle.Pkg17Styling09.scR_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.scR_cut

/-- info: 'SvelteStyle.Pkg17Styling09.scSs_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.scSs_cut

/-- info: 'SvelteStyle.Pkg17Styling09.scC_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.scC_cut

/-- info: 'SvelteStyle.Pkg17Styling09.cxIds_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cxIds_skip

/-- info: 'SvelteStyle.Pkg17Styling09.subj_cx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.subj_cx

/-- info: 'SvelteStyle.Pkg17Styling09.exI_cx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.exI_cx

/-- info: 'SvelteStyle.Pkg17Styling09.subj_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.subj_apart

/-- info: 'SvelteStyle.Pkg17Styling09.scC_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.scC_ne

/-- info: 'SvelteStyle.Pkg17Styling09.argIds_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.argIds_mem

/-- info: 'SvelteStyle.Pkg17Styling09.list_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.list_cut

/-- info: 'SvelteStyle.Pkg17Styling09.usedOf_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.usedOf_all

/-- info: 'SvelteStyle.Pkg17Styling09.cutI_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutI_append

/-- info: 'SvelteStyle.Pkg17Styling09.scopeI_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.scopeI_cut

/-- info: 'SvelteStyle.Pkg17Styling09.kf_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kf_occ

/-- info: 'SvelteStyle.Pkg17Styling09.kf_cxIds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kf_cxIds

/-- info: 'SvelteStyle.Pkg17Styling09.kf_lone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kf_lone

/-- info: 'SvelteStyle.Pkg17Styling09.kf_noEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kf_noEmpty

/-- info: 'SvelteStyle.Pkg17Styling09.kf_subj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.kf_subj

/-- info: 'SvelteStyle.Pkg17Styling09.removal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.removal

/-- info: 'SvelteStyle.Pkg17Styling09.cutL_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutL_free

/-- info: 'SvelteStyle.Pkg17Styling09.cutR_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutR_free

/-- info: 'SvelteStyle.Pkg17Styling09.cutS_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutS_free

/-- info: 'SvelteStyle.Pkg17Styling09.cutSs_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutSs_free

/-- info: 'SvelteStyle.Pkg17Styling09.cutI_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.cutI_free

/-- info: 'SvelteStyle.Pkg17Styling09.unused_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.unused_gone

/-- info: 'SvelteStyle.Pkg17Styling09.readCss_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.readCss_append

/-- info: 'SvelteStyle.Pkg17Styling09.read_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.read_scope

/-- info: 'SvelteStyle.Pkg17Styling09.eff_applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.eff_applies

/-- info: 'SvelteStyle.Pkg17Styling09.applies_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.applies_used

/-- info: 'SvelteStyle.Pkg17Styling09.css_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.css_append

/-- info: 'SvelteStyle.Pkg17Styling09.css_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.css_eff

/-- info: 'SvelteStyle.Pkg17Styling09.props_kf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.props_kf

/-- info: 'SvelteStyle.Pkg17Styling09.effG_kf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.effG_kf

/-- info: 'SvelteStyle.Pkg17Styling09.clean_kf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.clean_kf

/-- info: 'SvelteStyle.Pkg17Styling09.css_effSheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling09.css_effSheet
