/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: axiom audit (sec-annex-d-lean-checking).
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file
  order.
-/
import SvelteStyle.Pkg17Styling06Examples

/-- info: 'SvelteStyle.Pkg17Styling06.unseen_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.unseen_lt

/-- info: 'SvelteStyle.Pkg17Styling06.Below.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Below.trans

/-- info: 'SvelteStyle.Pkg17Styling06.nodeAll_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.nodeAll_eq

/-- info: 'SvelteStyle.Pkg17Styling06.kid_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.kid_size

/-- info: 'SvelteStyle.Pkg17Styling06.listAll_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.listAll_mem

/-- info: 'SvelteStyle.Pkg17Styling06.fragsAll_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.fragsAll_mem

/-- info: 'SvelteStyle.Pkg17Styling06.nodeAll_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.nodeAll_below

/-- info: 'SvelteStyle.Pkg17Styling06.listAll_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.listAll_get

/-- info: 'SvelteStyle.Pkg17Styling06.fragsAll_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.fragsAll_get

/-- info: 'SvelteStyle.Pkg17Styling06.nodeAll_kid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.nodeAll_kid

/-- info: 'SvelteStyle.Pkg17Styling06.below_nodeAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.below_nodeAll

/-- info: 'SvelteStyle.Pkg17Styling06.nodeAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.nodeAll_iff

/-- info: 'SvelteStyle.Pkg17Styling06.allNodes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.allNodes_iff

/-- info: 'SvelteStyle.Pkg17Styling06.elements_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.elements_iff

/-- info: 'SvelteStyle.Pkg17Styling06.subjects_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.subjects_iff

/-- info: 'SvelteStyle.Pkg17Styling06.InT.owner' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.InT.owner

/-- info: 'SvelteStyle.Pkg17Styling06.frag_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.frag_of

/-- info: 'SvelteStyle.Pkg17Styling06.Reach.mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Reach.mem

/-- info: 'SvelteStyle.Pkg17Styling06.Reach.lift' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Reach.lift

/-- info: 'SvelteStyle.Pkg17Styling06.closure_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.closure_sound

/-- info: 'SvelteStyle.Pkg17Styling06.closure_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.closure_complete

/-- info: 'SvelteStyle.Pkg17Styling06.closure_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.closure_iff

/-- info: 'SvelteStyle.Pkg17Styling06.mem_outs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mem_outs

/-- info: 'SvelteStyle.Pkg17Styling06.mem_gos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mem_gos

/-- info: 'SvelteStyle.Pkg17Styling06.mem_follow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mem_follow

/-- info: 'SvelteStyle.Pkg17Styling06.mem_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mem_decls

/-- info: 'SvelteStyle.Pkg17Styling06.mem_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mem_sites

/-- info: 'SvelteStyle.Pkg17Styling06.snip_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.snip_ids

/-- info: 'SvelteStyle.Pkg17Styling06.mem_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mem_keys

/-- info: 'SvelteStyle.Pkg17Styling06.up_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.up_sound

/-- info: 'SvelteStyle.Pkg17Styling06.up_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.up_complete

/-- info: 'SvelteStyle.Pkg17Styling06.ancestors_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.ancestors_iff

/-- info: 'SvelteStyle.Pkg17Styling06.scanFrags_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.scanFrags_mem

/-- info: 'SvelteStyle.Pkg17Styling06.scan_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.scan_block

/-- info: 'SvelteStyle.Pkg17Styling06.Stands.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Stands.mono

/-- info: 'SvelteStyle.Pkg17Styling06.scanList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.scanList_sound

/-- info: 'SvelteStyle.Pkg17Styling06.scan_sound_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.scan_sound_aux

/-- info: 'SvelteStyle.Pkg17Styling06.scan_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.scan_sound

/-- info: 'SvelteStyle.Pkg17Styling06.list_stands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.list_stands

/-- info: 'SvelteStyle.Pkg17Styling06.StandsOut.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.StandsOut.mono

/-- info: 'SvelteStyle.Pkg17Styling06.Stands.outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Stands.outer

/-- info: 'SvelteStyle.Pkg17Styling06.around_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.around_sound

/-- info: 'SvelteStyle.Pkg17Styling06.Covers.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Covers.sub

/-- info: 'SvelteStyle.Pkg17Styling06.Got.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Got.sub

/-- info: 'SvelteStyle.Pkg17Styling06.got_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.got_go

/-- info: 'SvelteStyle.Pkg17Styling06.found_got' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.found_got

/-- info: 'SvelteStyle.Pkg17Styling06.around_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.around_step

/-- info: 'SvelteStyle.Pkg17Styling06.beyond_got' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.beyond_got

/-- info: 'SvelteStyle.Pkg17Styling06.siblings_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.siblings_iff

/-- info: 'SvelteStyle.Pkg17Styling06.of_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.of_append

/-- info: 'SvelteStyle.Pkg17Styling06.of_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.of_empty

/-- info: 'SvelteStyle.Pkg17Styling06.mem_foldl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mem_foldl

/-- info: 'SvelteStyle.Pkg17Styling06.mem_folded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mem_folded

/-- info: 'SvelteStyle.Pkg17Styling06.entry_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.entry_fold

/-- info: 'SvelteStyle.Pkg17Styling06.mem_pruneItems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mem_pruneItems

/-- info: 'SvelteStyle.Pkg17Styling06.mem_prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mem_prune

/-- info: 'SvelteStyle.Pkg17Styling06.deep_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.deep_mem

/-- info: 'SvelteStyle.Pkg17Styling06.rels_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.rels_mem

/-- info: 'SvelteStyle.Pkg17Styling06.rels_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.rels_all

/-- info: 'SvelteStyle.Pkg17Styling06.sels_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.sels_mem

/-- info: 'SvelteStyle.Pkg17Styling06.sels_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.sels_filter

/-- info: 'SvelteStyle.Pkg17Styling06.truncate_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.truncate_mem

/-- info: 'SvelteStyle.Pkg17Styling06.truncate_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.truncate_deep

/-- info: 'SvelteStyle.Pkg17Styling06.comb_deep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.comb_deep

/-- info: 'SvelteStyle.Pkg17Styling06.matching_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.matching_deep

/-- info: 'SvelteStyle.Pkg17Styling06.within_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.within_append

/-- info: 'SvelteStyle.Pkg17Styling06.within_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.within_empty

/-- info: 'SvelteStyle.Pkg17Styling06.within_folded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.within_folded

/-- info: 'SvelteStyle.Pkg17Styling06.within_used' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.within_used

/-- info: 'SvelteStyle.Pkg17Styling06.within_ite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.within_ite

/-- info: 'SvelteStyle.Pkg17Styling06.within_ite2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.within_ite2

/-- info: 'SvelteStyle.Pkg17Styling06.apply_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.apply_from

/-- info: 'SvelteStyle.Pkg17Styling06.first_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.first_append

/-- info: 'SvelteStyle.Pkg17Styling06.last_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.last_append

/-- info: 'SvelteStyle.Pkg17Styling06.row_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.row_append

/-- info: 'SvelteStyle.Pkg17Styling06.row_noSrc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.row_noSrc

/-- info: 'SvelteStyle.Pkg17Styling06.beyond_of_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.beyond_of_exit

/-- info: 'SvelteStyle.Pkg17Styling06.exit_of_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.exit_of_beyond

/-- info: 'SvelteStyle.Pkg17Styling06.ends_hide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.ends_hide

/-- info: 'SvelteStyle.Pkg17Styling06.endsList_hide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.endsList_hide

/-- info: 'SvelteStyle.Pkg17Styling06.endsList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.endsList_append

/-- info: 'SvelteStyle.Pkg17Styling06.found_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.found_append

/-- info: 'SvelteStyle.Pkg17Styling06.found_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.found_last

/-- info: 'SvelteStyle.Pkg17Styling06.found_unhide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.found_unhide

/-- info: 'SvelteStyle.Pkg17Styling06.frag_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.frag_take

/-- info: 'SvelteStyle.Pkg17Styling06.beyond_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.beyond_next

/-- info: 'SvelteStyle.Pkg17Styling06.up_idx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.up_idx

/-- info: 'SvelteStyle.Pkg17Styling06.sem_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.sem_nil

/-- info: 'SvelteStyle.Pkg17Styling06.first_src' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.first_src

/-- info: 'SvelteStyle.Pkg17Styling06.last_src' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.last_src

/-- info: 'SvelteStyle.Pkg17Styling06.row_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.row_mid

/-- info: 'SvelteStyle.Pkg17Styling06.inst_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.inst_sem

/-- info: 'SvelteStyle.Pkg17Styling06.passes_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.passes_first

/-- info: 'SvelteStyle.Pkg17Styling06.block_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.block_sem

/-- info: 'SvelteStyle.Pkg17Styling06.iter_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.iter_sem

/-- info: 'SvelteStyle.Pkg17Styling06.rend_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.rend_sem

/-- info: 'SvelteStyle.Pkg17Styling06.ammP_of_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.ammP_of_attr

/-- info: 'SvelteStyle.Pkg17Styling06.chain_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.chain_apply

/-- info: 'SvelteStyle.Pkg17Styling06.simplesApply_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.simplesApply_sound

/-- info: 'SvelteStyle.Pkg17Styling06.mightApply_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mightApply_sound

/-- info: 'SvelteStyle.Pkg17Styling06.Fine.loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Fine.loc

/-- info: 'SvelteStyle.Pkg17Styling06.back_info' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.back_info

/-- info: 'SvelteStyle.Pkg17Styling06.fine_info' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.fine_info

/-- info: 'SvelteStyle.Pkg17Styling06.row_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.row_get

/-- info: 'SvelteStyle.Pkg17Styling06.back_of_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.back_of_row

/-- info: 'SvelteStyle.Pkg17Styling06.fine_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.fine_tree

/-- info: 'SvelteStyle.Pkg17Styling06.fine_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.fine_kids

/-- info: 'SvelteStyle.Pkg17Styling06.fine_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.fine_page

/-- info: 'SvelteStyle.Pkg17Styling06.fine_anc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.fine_anc

/-- info: 'SvelteStyle.Pkg17Styling06.fine_parent' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.fine_parent

/-- info: 'SvelteStyle.Pkg17Styling06.prev_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.prev_mem

/-- info: 'SvelteStyle.Pkg17Styling06.back_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.back_drop

/-- info: 'SvelteStyle.Pkg17Styling06.fine_prev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.fine_prev

/-- info: 'SvelteStyle.Pkg17Styling06.page_ancestors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.page_ancestors

/-- info: 'SvelteStyle.Pkg17Styling06.page_siblings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.page_siblings

/-- info: 'SvelteStyle.Pkg17Styling06.mem_els_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mem_els_map

/-- info: 'SvelteStyle.Pkg17Styling06.cand_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.cand_step

/-- info: 'SvelteStyle.Pkg17Styling06.comb_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.comb_marks

/-- info: 'SvelteStyle.Pkg17Styling06.sel_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.sel_marks

/-- info: 'SvelteStyle.Pkg17Styling06.match_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.match_marks

/-- info: 'SvelteStyle.Pkg17Styling06.plain_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.plain_ok

/-- info: 'SvelteStyle.Pkg17Styling06.plain_okD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.plain_okD

/-- info: 'SvelteStyle.Pkg17Styling06.Plain.rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Plain.rel

/-- info: 'SvelteStyle.Pkg17Styling06.Plain.okRels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Plain.okRels

/-- info: 'SvelteStyle.Pkg17Styling06.Plain.frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Plain.frag

/-- info: 'SvelteStyle.Pkg17Styling06.matching_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.matching_plain

/-- info: 'SvelteStyle.Pkg17Styling06.ctxs_of_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.ctxs_of_rules

/-- info: 'SvelteStyle.Pkg17Styling06.ctxs_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.ctxs_occ

/-- info: 'SvelteStyle.Pkg17Styling06.ctxs_parent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.ctxs_parent

/-- info: 'SvelteStyle.Pkg17Styling06.ctxs_around' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.ctxs_around

/-- info: 'SvelteStyle.Pkg17Styling06.occ_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.occ_deep

/-- info: 'SvelteStyle.Pkg17Styling06.occ_rels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.occ_rels

/-- info: 'SvelteStyle.Pkg17Styling06.occ_sels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.occ_sels

/-- info: 'SvelteStyle.Pkg17Styling06.cost_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.cost_rule

/-- info: 'SvelteStyle.Pkg17Styling06.cT_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.cT_length

/-- info: 'SvelteStyle.Pkg17Styling06.cR_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.cR_length

/-- info: 'SvelteStyle.Pkg17Styling06.fuel_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.fuel_enough

/-- info: 'SvelteStyle.Pkg17Styling06.simples_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.simples_fits

/-- info: 'SvelteStyle.Pkg17Styling06.simples_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.simples_fit

/-- info: 'SvelteStyle.Pkg17Styling06.mapM_none_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mapM_none_some

/-- info: 'SvelteStyle.Pkg17Styling06.plain_not_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.plain_not_global

/-- info: 'SvelteStyle.Pkg17Styling06.used_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.used_iff

/-- info: 'SvelteStyle.Pkg17Styling06.entry_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.entry_marked

/-- info: 'SvelteStyle.Pkg17Styling06.used_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.used_of

/-- info: 'SvelteStyle.Pkg17Styling06.last_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.last_step

/-- info: 'SvelteStyle.Pkg17Styling06.unused_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.unused_reported

/-- info: 'SvelteStyle.Pkg17Styling06.fit_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.fit_marked

/-- info: 'SvelteStyle.Pkg17Styling06.snippet_analyzed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.snippet_analyzed

/-- info: 'SvelteStyle.Pkg17Styling06.page_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.page_elements

/-- info: 'SvelteStyle.Pkg17Styling06.foreign_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.foreign_render

/-- info: 'SvelteStyle.Pkg17Styling06.descendant_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.descendant_iff

/-- info: 'SvelteStyle.Pkg17Styling06.sibling_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.sibling_iff

/-- info: 'SvelteStyle.Pkg17Styling06.inHead_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.inHead_cons

/-- info: 'SvelteStyle.Pkg17Styling06.inHead_rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.inHead_rest

/-- info: 'SvelteStyle.Pkg17Styling06.inHead_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.inHead_push

/-- info: 'SvelteStyle.Pkg17Styling06.site_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.site_head

/-- info: 'SvelteStyle.Pkg17Styling06.decl_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.decl_head

/-- info: 'SvelteStyle.Pkg17Styling06.up_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.up_reached

/-- info: 'SvelteStyle.Pkg17Styling06.path_reached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.path_reached

/-- info: 'SvelteStyle.Pkg17Styling06.frag_tgIn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.frag_tgIn

/-- info: 'SvelteStyle.Pkg17Styling06.found_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.found_reached

/-- info: 'SvelteStyle.Pkg17Styling06.beside_tgIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.beside_tgIn

/-- info: 'SvelteStyle.Pkg17Styling06.beyond_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.beyond_reached

/-- info: 'SvelteStyle.Pkg17Styling06.below_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.below_head

/-- info: 'SvelteStyle.Pkg17Styling06.downList_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.downList_hit

/-- info: 'SvelteStyle.Pkg17Styling06.downFrags_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.downFrags_hit

/-- info: 'SvelteStyle.Pkg17Styling06.down_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.down_step

/-- info: 'SvelteStyle.Pkg17Styling06.down_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.down_hit

/-- info: 'SvelteStyle.Pkg17Styling06.list_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.list_hit

/-- info: 'SvelteStyle.Pkg17Styling06.desc_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.desc_reached

/-- info: 'SvelteStyle.Pkg17Styling06.closed_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.closed_reached

/-- info: 'SvelteStyle.Pkg17Styling06.subject_reached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.subject_reached

/-- info: 'SvelteStyle.Pkg17Styling06.els_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.els_reached

/-- info: 'SvelteStyle.Pkg17Styling06.DistinctEls.inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.DistinctEls.inj

/-- info: 'SvelteStyle.Pkg17Styling06.head_not_compared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.head_not_compared

/-- info: 'SvelteStyle.Pkg17Styling06.head_unmarked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.head_unmarked

/-- info: 'SvelteStyle.Pkg17Styling06.eff_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.eff_matches

/-- info: 'SvelteStyle.Pkg17Styling06.eff_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.eff_rule

/-- info: 'SvelteStyle.Pkg17Styling06.own_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.own_elements

/-- info: 'SvelteStyle.Pkg17Styling06.mRels_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.mRels_last

/-- info: 'SvelteStyle.Pkg17Styling06.needsS_bears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.needsS_bears

/-- info: 'SvelteStyle.Pkg17Styling06.needsL_bears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.needsL_bears

/-- info: 'SvelteStyle.Pkg17Styling06.needsR_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.needsR_last

/-- info: 'SvelteStyle.Pkg17Styling06.needsC_bears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.needsC_bears

/-- info: 'SvelteStyle.Pkg17Styling06.only_own_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.only_own_elements

/-- info: 'SvelteStyle.Pkg17Styling06.plain_needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.plain_needs

/-- info: 'SvelteStyle.Pkg17Styling06.eff_bears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.eff_bears

/-- info: 'SvelteStyle.Pkg17Styling06.rule_only_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.rule_only_own

/-- info: 'SvelteStyle.Pkg17Styling06.head_no_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.head_no_match

/-- info: 'SvelteStyle.Pkg17Styling06.nested_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.nested_style

/-- info: 'SvelteStyle.Pkg17Styling06.barren_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.barren_rel

/-- info: 'SvelteStyle.Pkg17Styling06.unfit_orig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.unfit_orig

/-- info: 'SvelteStyle.Pkg17Styling06.barren_not_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.barren_not_global

/-- info: 'SvelteStyle.Pkg17Styling06.ite_cont' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.ite_cont

/-- info: 'SvelteStyle.Pkg17Styling06.simples_unfit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.simples_unfit

/-- info: 'SvelteStyle.Pkg17Styling06.any_map_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.any_map_false

/-- info: 'SvelteStyle.Pkg17Styling06.sel_unfit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.sel_unfit

/-- info: 'SvelteStyle.Pkg17Styling06.cR_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.cR_both

/-- info: 'SvelteStyle.Pkg17Styling06.unfit_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.unfit_fails

/-- info: 'SvelteStyle.Pkg17Styling06.around_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.around_up

/-- info: 'SvelteStyle.Pkg17Styling06.silent_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.silent_append

/-- info: 'SvelteStyle.Pkg17Styling06.silent_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.silent_empty

/-- info: 'SvelteStyle.Pkg17Styling06.silent_folded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.silent_folded

/-- info: 'SvelteStyle.Pkg17Styling06.silent_used' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.silent_used

/-- info: 'SvelteStyle.Pkg17Styling06.silent_ite' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.silent_ite

/-- info: 'SvelteStyle.Pkg17Styling06.silent_ite2' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.silent_ite2

/-- info: 'SvelteStyle.Pkg17Styling06.range_full' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.range_full

/-- info: 'SvelteStyle.Pkg17Styling06.unfit_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.unfit_silent

/-- info: 'SvelteStyle.Pkg17Styling06.ctxs_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.ctxs_block

/-- info: 'SvelteStyle.Pkg17Styling06.ruleAt_ctxs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.ruleAt_ctxs

/-- info: 'SvelteStyle.Pkg17Styling06.unfit_unused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.unfit_unused

/-- info: 'SvelteStyle.Pkg17Styling06.applied_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.applied_marked

/-- info: 'SvelteStyle.Pkg17Styling06.lay_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.lay_append

/-- info: 'SvelteStyle.Pkg17Styling06.rend_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.rend_shows

/-- info: 'SvelteStyle.Pkg17Styling06.page_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.page_any

/-- info: 'SvelteStyle.Pkg17Styling06.frag_in' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.frag_in

/-- info: 'SvelteStyle.Pkg17Styling06.shows_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.shows_known

/-- info: 'SvelteStyle.Pkg17Styling06.known_tree' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.known_tree

/-- info: 'SvelteStyle.Pkg17Styling06.known_kids' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.known_kids

/-- info: 'SvelteStyle.Pkg17Styling06.any_page_bears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.any_page_bears

/-- info: 'SvelteStyle.Pkg17Styling06.any_page_only_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.any_page_only_own

/-- info: 'SvelteStyle.Pkg17Styling06.any_page_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.any_page_own

/-- info: 'SvelteStyle.Pkg17Styling06.Unfit.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Unfit.mono

/-- info: 'SvelteStyle.Pkg17Styling06.absent_unused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.absent_unused

/-- info: 'SvelteStyle.Pkg17Styling06.head_unused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.head_unused

/-- info: 'SvelteStyle.Pkg17Styling06.head_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.head_never

/-- info: 'SvelteStyle.Pkg17Styling06.applied_bears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.applied_bears

/-- info: 'SvelteStyle.Pkg17Styling06.texts_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.texts_ok

/-- info: 'SvelteStyle.Pkg17Styling06.lay_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.lay_push

/-- info: 'SvelteStyle.Pkg17Styling06.render_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.render_ok

/-- info: 'SvelteStyle.Pkg17Styling06.page_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.page_ok

/-- info: 'SvelteStyle.Pkg17Styling06.anyLays_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.anyLays_ok

/-- info: 'SvelteStyle.Pkg17Styling06.any_page_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.any_page_ok

/-- info: 'SvelteStyle.Pkg17Styling06.Examples.unfit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Examples.unfit_ok

/-- info: 'SvelteStyle.Pkg17Styling06.Examples.headApart_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling06.Examples.headApart_ok
