/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: axiom audit of `R17Named.lean`,
  `R17NamedPrune.lean`, `R17NamedExamples.lean`, `R17Global.lean`, `R17GlobalExamples.lean` and
  `R17NamedExec.lean`. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example
  `sorryAx` (sec-annex-d-lean-checking).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17NamedExamples
import SvelteStyle.R17NamedCommand
import SvelteStyle.R17GlobalExamples
import SvelteStyle.R17NamedExec

/-- info: 'SvelteStyle.Integ.rendX_of_rendN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendX_of_rendN

/-- info: 'SvelteStyle.Integ.namedX_of_namedN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.namedX_of_namedN

/-- info: 'SvelteStyle.Integ.nosrcN_of_nosrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.nosrcN_of_nosrc

/-- info: 'SvelteStyle.Integ.nosrcN_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.nosrcN_append

/-- info: 'SvelteStyle.Integ.bad_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.bad_none

/-- info: 'SvelteStyle.Integ.bad_foreign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.bad_foreign

/-- info: 'SvelteStyle.Integ.nosrcN_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.nosrcN_mem

/-- info: 'SvelteStyle.Integ.rendX_named_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendX_named_bad

/-- info: 'SvelteStyle.Integ.lay_nosrcN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.lay_nosrcN

/-- info: 'SvelteStyle.Integ.lay_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.lay_split

/-- info: 'SvelteStyle.Integ.pieces_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.pieces_split

/-- info: 'SvelteStyle.Integ.compNamed_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.compNamed_split

/-- info: 'SvelteStyle.Integ.mem_midN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mem_midN

/-- info: 'SvelteStyle.Integ.mem_mid2N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mem_mid2N

/-- info: 'SvelteStyle.Integ.rendX_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendX_def

/-- info: 'SvelteStyle.Integ.rendX_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendX_stop

/-- info: 'SvelteStyle.Integ.rendX_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendX_last

/-- info: 'SvelteStyle.Integ.rendX_slot_nosrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendX_slot_nosrc

/-- info: 'SvelteStyle.Integ.rendX_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendX_walk

/-- info: 'SvelteStyle.Integ.sparseN_of_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sparseN_of_sparse

/-- info: 'SvelteStyle.Integ.nosrcN_sparseN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.nosrcN_sparseN

/-- info: 'SvelteStyle.Integ.foreign_ftn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.foreign_ftn

/-- info: 'SvelteStyle.Integ.around_ftn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.around_ftn

/-- info: 'SvelteStyle.Integ.husP_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.husP_split

/-- info: 'SvelteStyle.Integ.lay_kidsOKN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.lay_kidsOKN

/-- info: 'SvelteStyle.Integ.lay_ftn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.lay_ftn

/-- info: 'SvelteStyle.Integ.rendX_ftn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendX_ftn

/-- info: 'SvelteStyle.Integ.treePos_parentOKN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.treePos_parentOKN

/-- info: 'SvelteStyle.Integ.kidsPos_parentOKN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.kidsPos_parentOKN

/-- info: 'SvelteStyle.Integ.sibHypDoc_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibHypDoc_named

/-- info: 'SvelteStyle.Integ.lay_ta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.lay_ta

/-- info: 'SvelteStyle.Integ.rendX_ta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendX_ta

/-- info: 'SvelteStyle.Integ.goodI_of_rendersN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.goodI_of_rendersN

/-- info: 'SvelteStyle.Integ.chain_of_docN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.chain_of_docN

/-- info: 'SvelteStyle.Integ.prune_sound_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_named

/-- info: 'SvelteStyle.Integ.isGlobalFM_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.isGlobalFM_lead

/-- info: 'SvelteStyle.Integ.everyIsGlobal_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.everyIsGlobal_lead

/-- info: 'SvelteStyle.Integ.chainG_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.chainG_apply

/-- info: 'SvelteStyle.Integ.truncate_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.truncate_lead

/-- info: 'SvelteStyle.Integ.prune_sound_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_lead

/-- info: 'SvelteStyle.R17NamedExamples.reqNP_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17NamedExamples.reqNP_good

/-- info: 'SvelteStyle.R17NamedExamples.tN_named_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17NamedExamples.tN_named_kept

/-- info: 'SvelteStyle.R17GlobalExamples.leadGlobal_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17GlobalExamples.leadGlobal_root

/-- info: 'SvelteStyle.R17GlobalExamples.leadGlobal_glob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17GlobalExamples.leadGlobal_glob

/-- info: 'SvelteStyle.R17GlobalExamples.tW_root_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17GlobalExamples.tW_root_kept

/-- info: 'SvelteStyle.R17GlobalExamples.tW_glob_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17GlobalExamples.tW_glob_kept

/-- info: 'SvelteStyle.R17NamedExamples.around_eq_of_nonforeign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17NamedExamples.around_eq_of_nonforeign

/-- info: 'SvelteStyle.R17NamedExamples.not_foreign_src' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.R17NamedExamples.not_foreign_src

/-- info: 'SvelteStyle.R17NamedExamples.spanN_not_foreign' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.R17NamedExamples.spanN_not_foreign

/-- info: 'SvelteStyle.R17NamedExamples.slotWrapPos_not_rendersI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17NamedExamples.slotWrapPos_not_rendersI

/-- info: 'SvelteStyle.R17NamedExamples.slotWrapPos_rendersN_not_rendersI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17NamedExamples.slotWrapPos_rendersN_not_rendersI

/-- info: 'SvelteStyle.Integ.sibHypDocQ_of_doc' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibHypDocQ_of_doc

/-- info: 'SvelteStyle.Integ.sibHypDocQ_of_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.sibHypDocQ_of_named

/-- info: 'SvelteStyle.Integ.chain_of_docQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.chain_of_docQ

/-- info: 'SvelteStyle.Integ.mRels_drop_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mRels_drop_left

/-- info: 'SvelteStyle.Integ.matchesWith_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.matchesWith_lead

/-- info: 'SvelteStyle.Integ.prune_sound_leadQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_leadQ

/-- info: 'SvelteStyle.Integ.prune_sound_lead_integ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_lead_integ

/-- info: 'SvelteStyle.Integ.prune_sound_lead_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.prune_sound_lead_named

/-- info: 'SvelteStyle.R17GlobalExamples.hostP_no_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17GlobalExamples.hostP_no_match

/-- info: 'SvelteStyle.R17GlobalExamples.tW_host_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.R17GlobalExamples.tW_host_kept

/-- info: 'SvelteStyle.Integ.lay_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.lay_append

/-- info: 'SvelteStyle.Integ.lay_singles' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Integ.lay_singles

/-- info: 'SvelteStyle.Integ.lay_items' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.lay_items

/-- info: 'SvelteStyle.Integ.lay_item' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.lay_item

/-- info: 'SvelteStyle.Integ.perm_swap_mid' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.perm_swap_mid

/-- info: 'SvelteStyle.Integ.perm_front' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.perm_front

/-- info: 'SvelteStyle.Integ.layPieces_perm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.layPieces_perm

/-- info: 'SvelteStyle.Integ.layPiecesI_perm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.layPiecesI_perm

/-- info: 'SvelteStyle.Integ.flatMap_ite_notin' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.flatMap_ite_notin

/-- info: 'SvelteStyle.Integ.flatMap_ite_perm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Integ.flatMap_ite_perm

/-- info: 'SvelteStyle.Integ.flatMap_filter_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.flatMap_filter_perm

/-- info: 'SvelteStyle.Integ.namedOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.namedOf_eq

/-- info: 'SvelteStyle.Integ.slotName_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.slotName_has

/-- info: 'SvelteStyle.Integ.renderPickN_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.renderPickN_eq

/-- info: 'SvelteStyle.Integ.rendN_iter_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.rendN_iter_range

/-- info: 'SvelteStyle.Integ.renderN_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.renderN_node

/-- info: 'SvelteStyle.Integ.renderN_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.renderN_frag

/-- info: 'SvelteStyle.Integ.renderN_frags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.renderN_frags

/-- info: 'SvelteStyle.Integ.namedInst_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.namedInst_named

/-- info: 'SvelteStyle.Integ.markN_info' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.markN_info

/-- info: 'SvelteStyle.Integ.markN_foreign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.markN_foreign

/-- info: 'SvelteStyle.Integ.markN_around' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.markN_around

/-- info: 'SvelteStyle.Integ.markN_lay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.markN_lay

/-- info: 'SvelteStyle.Integ.mark_rendN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mark_rendN

/-- info: 'SvelteStyle.Integ.mark_namedN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.mark_namedN

/-- info: 'SvelteStyle.Integ.documentN_rendersN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.documentN_rendersN

/-- info: 'SvelteStyle.Integ.cssNamed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.cssNamed_sound

/-- info: 'SvelteStyle.Integ.cssNamed_sound_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Integ.cssNamed_sound_lead
