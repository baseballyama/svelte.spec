/-
  Annex D.6 (SvelteRender): axiom audit of the package 16-special-elements-06, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg16SpecialElements06.lean`, `...Make.lean`, `...Tree.lean`, `...Inv.lean`, `...Flush.lean`, `...State.lean`,
  `...Reqs.lean`, `...Shown.lean`, `...Command.lean` and `...Examples.lean` is listed here.
-/

import SvelteRender.Pkg16SpecialElements06Command
import SvelteRender.Pkg16SpecialElements06Shown
import SvelteRender.Pkg16SpecialElements06Examples

/-- info: 'SvelteRender.Pkg16SpecialElements06.before_nil' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.before_nil

/-- info: 'SvelteRender.Pkg16SpecialElements06.before_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.before_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.without_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.without_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.before_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.before_cons

/-- info: 'SvelteRender.Pkg16SpecialElements06.without_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.without_cons

/-- info: 'SvelteRender.Pkg16SpecialElements06.before_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.before_none

/-- info: 'SvelteRender.Pkg16SpecialElements06.before_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.before_empty

/-- info: 'SvelteRender.Pkg16SpecialElements06.without_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.without_none

/-- info: 'SvelteRender.Pkg16SpecialElements06.without_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.without_all

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_without

/-- info: 'SvelteRender.Pkg16SpecialElements06.before_before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.before_before

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_before

/-- info: 'SvelteRender.Pkg16SpecialElements06.domsL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.domsL_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.idsL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.idsL_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.boxesL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.boxesL_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.titlesL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.titlesL_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.staleL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.staleL_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.headNodes_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.headNodes_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.segSlots_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.segSlots_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.bkeysL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.bkeysL_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.doms_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.doms_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.domsL_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.domsL_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.boxes_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.boxes_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.boxesL_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.boxesL_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_headNodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_headNodes

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_segSlots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_segSlots

/-- info: 'SvelteRender.Pkg16SpecialElements06.headNodes_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.headNodes_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.titles_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.titles_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.titlesL_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.titlesL_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.titles_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.titles_sub

/-- info: 'SvelteRender.Pkg16SpecialElements06.titlesL_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.titlesL_sub

/-- info: 'SvelteRender.Pkg16SpecialElements06.labels_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.labels_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.labels_congr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.labels_congr

/-- info: 'SvelteRender.Pkg16SpecialElements06.out_add_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.out_add_nil

/-- info: 'SvelteRender.Pkg16SpecialElements06.out_nil_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.out_nil_add

/-- info: 'SvelteRender.Pkg16SpecialElements06.out_add_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.out_add_assoc

/-- info: 'SvelteRender.Pkg16SpecialElements06.Mk.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Mk.nil

/-- info: 'SvelteRender.Pkg16SpecialElements06.Mk.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Mk.append

/-- info: 'SvelteRender.Pkg16SpecialElements06.stamp_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.stamp_clean

/-- info: 'SvelteRender.Pkg16SpecialElements06.mkTitles_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mkTitles_spec

/-- info: 'SvelteRender.Pkg16SpecialElements06.frag_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.frag_spec

/-- info: 'SvelteRender.Pkg16SpecialElements06.Mk.branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Mk.branch

/-- info: 'SvelteRender.Pkg16SpecialElements06.mkKeys_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mkKeys_spec

/-- info: 'SvelteRender.Pkg16SpecialElements06.nodup_eraseDups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.nodup_eraseDups

/-- info: 'SvelteRender.Pkg16SpecialElements06.keysOf_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.keysOf_nodup

/-- info: 'SvelteRender.Pkg16SpecialElements06.before_nest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.before_nest

/-- info: 'SvelteRender.Pkg16SpecialElements06.insertEl_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.insertEl_ok

/-- info: 'SvelteRender.Pkg16SpecialElements06.insertNew_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.insertNew_ok

/-- info: 'SvelteRender.Pkg16SpecialElements06.append_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.append_ok

/-- info: 'SvelteRender.Pkg16SpecialElements06.labels_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.labels_none

/-- info: 'SvelteRender.Pkg16SpecialElements06.Mk.el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Mk.el

/-- info: 'SvelteRender.Pkg16SpecialElements06.Mk.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Mk.block

/-- info: 'SvelteRender.Pkg16SpecialElements06.Mk.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Mk.comp

/-- info: 'SvelteRender.Pkg16SpecialElements06.Mk.seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Mk.seg

/-- info: 'SvelteRender.Pkg16SpecialElements06.succ_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.succ_ok

/-- info: 'SvelteRender.Pkg16SpecialElements06.mkN_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mkN_spec

/-- info: 'SvelteRender.Pkg16SpecialElements06.mkL_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mkL_spec

/-- info: 'SvelteRender.Pkg16SpecialElements06.mkHeads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mkHeads_spec

/-- info: 'SvelteRender.Pkg16SpecialElements06.mkFrag_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mkFrag_spec

/-- info: 'SvelteRender.Pkg16SpecialElements06.placed_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.placed_le

/-- info: 'SvelteRender.Pkg16SpecialElements06.placedL_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.placedL_le

/-- info: 'SvelteRender.Pkg16SpecialElements06.count_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.count_le_one

/-- info: 'SvelteRender.Pkg16SpecialElements06.doms_boxes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.doms_boxes

/-- info: 'SvelteRender.Pkg16SpecialElements06.boxes_num' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.boxes_num

/-- info: 'SvelteRender.Pkg16SpecialElements06.boxesL_num' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.boxesL_num

/-- info: 'SvelteRender.Pkg16SpecialElements06.unique_of_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.unique_of_nodup

/-- info: 'SvelteRender.Pkg16SpecialElements06.box_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.box_unique

/-- info: 'SvelteRender.Pkg16SpecialElements06.title_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.title_unique

/-- info: 'SvelteRender.Pkg16SpecialElements06.lookup_none' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.lookup_none

/-- info: 'SvelteRender.Pkg16SpecialElements06.lookup_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.lookup_some

/-- info: 'SvelteRender.Pkg16SpecialElements06.look_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.look_mem

/-- info: 'SvelteRender.Pkg16SpecialElements06.look_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.look_none

/-- info: 'SvelteRender.Pkg16SpecialElements06.box_host' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.box_host

/-- info: 'SvelteRender.Pkg16SpecialElements06.boxL_host' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.boxL_host

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_keep

/-- info: 'SvelteRender.Pkg16SpecialElements06.keep_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.keep_perm

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_idsL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_idsL

/-- info: 'SvelteRender.Pkg16SpecialElements06.place_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.place_spec

/-- info: 'SvelteRender.Pkg16SpecialElements06.idsL_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.idsL_eq

/-- info: 'SvelteRender.Pkg16SpecialElements06.boxesL_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.boxesL_eq

/-- info: 'SvelteRender.Pkg16SpecialElements06.titlesL_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.titlesL_eq

/-- info: 'SvelteRender.Pkg16SpecialElements06.bkeysL_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.bkeysL_eq

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_boxesL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_boxesL

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_idsL'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_idsL'

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_titlesL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_titlesL

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_bkeysL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_bkeysL

/-- info: 'SvelteRender.Pkg16SpecialElements06.staleL_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.staleL_perm

/-- info: 'SvelteRender.Pkg16SpecialElements06.staleL_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.staleL_filter

/-- info: 'SvelteRender.Pkg16SpecialElements06.count_ids_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.count_ids_filter

/-- info: 'SvelteRender.Pkg16SpecialElements06.same_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.same_inst

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.ids_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.ids_eq

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.titles_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.titles_eq

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.key_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.key_eq

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.stale_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.stale_eq

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.bkeys_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.bkeys_mem

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.boxes_new' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.boxes_new

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.boxes_old' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.boxes_old

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.sub

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.doms_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.doms_eq

/-- info: 'SvelteRender.Pkg16SpecialElements06.box_kind_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.box_kind_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.boxes_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.boxes_fwd

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.boxes_bwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.boxes_bwd

/-- info: 'SvelteRender.Pkg16SpecialElements06.flat_look' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.flat_look

/-- info: 'SvelteRender.Pkg16SpecialElements06.segNums_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.segNums_sub

/-- info: 'SvelteRender.Pkg16SpecialElements06.isRoot_boxes' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.isRoot_boxes

/-- info: 'SvelteRender.Pkg16SpecialElements06.isRoot_repl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.isRoot_repl

/-- info: 'SvelteRender.Pkg16SpecialElements06.nodup_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.nodup_mid

/-- info: 'SvelteRender.Pkg16SpecialElements06.Pl.ids_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Pl.ids_mem

/-- info: 'SvelteRender.Pkg16SpecialElements06.Pl.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Pl.kept

/-- info: 'SvelteRender.Pkg16SpecialElements06.Pl.fresh' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Pl.fresh

/-- info: 'SvelteRender.Pkg16SpecialElements06.Pl.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Pl.count

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.old

/-- info: 'SvelteRender.Pkg16SpecialElements06.runBlock_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.runBlock_spec

/-- info: 'SvelteRender.Pkg16SpecialElements06.dead_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.dead_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.inv_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.inv_block

/-- info: 'SvelteRender.Pkg16SpecialElements06.dueL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.dueL_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_dueL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_dueL

/-- info: 'SvelteRender.Pkg16SpecialElements06.dueL_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.dueL_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.dueL_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.dueL_sub

/-- info: 'SvelteRender.Pkg16SpecialElements06.stepN_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.stepN_spec

/-- info: 'SvelteRender.Pkg16SpecialElements06.stepL_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.stepL_spec

/-- info: 'SvelteRender.Pkg16SpecialElements06.owned_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.owned_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.ownedL_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.ownedL_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_ownedL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_ownedL

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.owned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.owned

/-- info: 'SvelteRender.Pkg16SpecialElements06.stq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.stq

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_collect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_collect

/-- info: 'SvelteRender.Pkg16SpecialElements06.nodup_collect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.nodup_collect

/-- info: 'SvelteRender.Pkg16SpecialElements06.due_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.due_of

/-- info: 'SvelteRender.Pkg16SpecialElements06.Trav.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Trav.start

/-- info: 'SvelteRender.Pkg16SpecialElements06.Trav.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Trav.step

/-- info: 'SvelteRender.Pkg16SpecialElements06.Trav.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Trav.finish

/-- info: 'SvelteRender.Pkg16SpecialElements06.loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.loop_spec

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.stale_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.stale_le

/-- info: 'SvelteRender.Pkg16SpecialElements06.step_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.step_none

/-- info: 'SvelteRender.Pkg16SpecialElements06.step_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.step_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.loop_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.loop_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.look_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.look_congr

/-- info: 'SvelteRender.Pkg16SpecialElements06.flatMap_congr'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.flatMap_congr'

/-- info: 'SvelteRender.Pkg16SpecialElements06.inv_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.inv_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.inv_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.inv_prepend

/-- info: 'SvelteRender.Pkg16SpecialElements06.inv_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.inv_mount

/-- info: 'SvelteRender.Pkg16SpecialElements06.inv_unmount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.inv_unmount

/-- info: 'SvelteRender.Pkg16SpecialElements06.mark_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mark_eq

/-- info: 'SvelteRender.Pkg16SpecialElements06.markL_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.markL_eq

/-- info: 'SvelteRender.Pkg16SpecialElements06.mark_roots' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mark_roots

/-- info: 'SvelteRender.Pkg16SpecialElements06.inv_mark' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.inv_mark

/-- info: 'SvelteRender.Pkg16SpecialElements06.inv_setTitle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.inv_setTitle

/-- info: 'SvelteRender.Pkg16SpecialElements06.setTitle_next' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.setTitle_next

/-- info: 'SvelteRender.Pkg16SpecialElements06.assigns_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.assigns_spec

/-- info: 'SvelteRender.Pkg16SpecialElements06.Later.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Later.refl

/-- info: 'SvelteRender.Pkg16SpecialElements06.Later.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Later.trans

/-- info: 'SvelteRender.Pkg16SpecialElements06.later_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.later_set

/-- info: 'SvelteRender.Pkg16SpecialElements06.eval_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.eval_congr

/-- info: 'SvelteRender.Pkg16SpecialElements06.title_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.title_congr

/-- info: 'SvelteRender.Pkg16SpecialElements06.direct_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.direct_sub

/-- info: 'SvelteRender.Pkg16SpecialElements06.dirty_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.dirty_false

/-- info: 'SvelteRender.Pkg16SpecialElements06.titleText_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.titleText_parts

/-- info: 'SvelteRender.Pkg16SpecialElements06.clean_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.clean_text

/-- info: 'SvelteRender.Pkg16SpecialElements06.needsRun_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.needsRun_record

/-- info: 'SvelteRender.Pkg16SpecialElements06.RecOk.later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.RecOk.later

/-- info: 'SvelteRender.Pkg16SpecialElements06.trav_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.trav_ok

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_runs

/-- info: 'SvelteRender.Pkg16SpecialElements06.runs_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.runs_sub

/-- info: 'SvelteRender.Pkg16SpecialElements06.flush_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.flush_eq

/-- info: 'SvelteRender.Pkg16SpecialElements06.runs_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.runs_nodup

/-- info: 'SvelteRender.Pkg16SpecialElements06.lastRun_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.lastRun_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.lastRun_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.lastRun_none

/-- info: 'SvelteRender.Pkg16SpecialElements06.lastRun_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.lastRun_one

/-- info: 'SvelteRender.Pkg16SpecialElements06.flush_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.flush_ok

/-- info: 'SvelteRender.Pkg16SpecialElements06.mounted_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mounted_mk

/-- info: 'SvelteRender.Pkg16SpecialElements06.mount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mount_eq

/-- info: 'SvelteRender.Pkg16SpecialElements06.step_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.step_ok

/-- info: 'SvelteRender.Pkg16SpecialElements06.reach_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.reach_ok

/-- info: 'SvelteRender.Pkg16SpecialElements06.box_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.box_disjoint

/-- info: 'SvelteRender.Pkg16SpecialElements06.kids_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.kids_mem

/-- info: 'SvelteRender.Pkg16SpecialElements06.head_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.head_only

/-- info: 'SvelteRender.Pkg16SpecialElements06.setTitle_lab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.setTitle_lab

/-- info: 'SvelteRender.Pkg16SpecialElements06.mount_lab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mount_lab

/-- info: 'SvelteRender.Pkg16SpecialElements06.mount_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mount_head

/-- info: 'SvelteRender.Pkg16SpecialElements06.head_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.head_order

/-- info: 'SvelteRender.Pkg16SpecialElements06.head_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.head_sorted

/-- info: 'SvelteRender.Pkg16SpecialElements06.head_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.head_before

/-- info: 'SvelteRender.Pkg16SpecialElements06.without_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.without_filter

/-- info: 'SvelteRender.Pkg16SpecialElements06.unmount_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.unmount_head

/-- info: 'SvelteRender.Pkg16SpecialElements06.owned_mount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.owned_mount

/-- info: 'SvelteRender.Pkg16SpecialElements06.flush_destroy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.flush_destroy

/-- info: 'SvelteRender.Pkg16SpecialElements06.titleText_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.titleText_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.titleText_nullish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.titleText_nullish

/-- info: 'SvelteRender.Pkg16SpecialElements06.titleText_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.titleText_value

/-- info: 'SvelteRender.Pkg16SpecialElements06.flush_titles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.flush_titles

/-- info: 'SvelteRender.Pkg16SpecialElements06.title_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.title_current

/-- info: 'SvelteRender.Pkg16SpecialElements06.title_updated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.title_updated

/-- info: 'SvelteRender.Pkg16SpecialElements06.title_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.title_shown

/-- info: 'SvelteRender.Pkg16SpecialElements06.title_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.title_alone

/-- info: 'SvelteRender.Pkg16SpecialElements06.runsOf_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.runsOf_map

/-- info: 'SvelteRender.Pkg16SpecialElements06.title_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.title_mount

/-- info: 'SvelteRender.Pkg16SpecialElements06.flush_has_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.flush_has_run

/-- info: 'SvelteRender.Pkg16SpecialElements06.first_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.first_runs

/-- info: 'SvelteRender.Pkg16SpecialElements06.set_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.set_same

/-- info: 'SvelteRender.Pkg16SpecialElements06.step_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.step_log

/-- info: 'SvelteRender.Pkg16SpecialElements06.step_titles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.step_titles

/-- info: 'SvelteRender.Pkg16SpecialElements06.step_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.step_next

/-- info: 'SvelteRender.Pkg16SpecialElements06.destroyed_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.destroyed_silent

/-- info: 'SvelteRender.Pkg16SpecialElements06.title_direct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.title_direct

/-- info: 'SvelteRender.Pkg16SpecialElements06.title_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.title_unchanged

/-- info: 'SvelteRender.Pkg16SpecialElements06.title_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.title_nullish

/-- info: 'SvelteRender.Pkg16SpecialElements06.mark_stale' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mark_stale

/-- info: 'SvelteRender.Pkg16SpecialElements06.unmount_title' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.unmount_title

/-- info: 'SvelteRender.Pkg16SpecialElements06.flush_title_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.flush_title_kept

/-- info: 'SvelteRender.Pkg16SpecialElements06.Ex.r0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Ex.r0

/-- info: 'SvelteRender.Pkg16SpecialElements06.Ex.r1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Ex.r1

/-- info: 'SvelteRender.Pkg16SpecialElements06.Ex.r2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Ex.r2

/-- info: 'SvelteRender.Pkg16SpecialElements06.Ex.r3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Ex.r3

/-- info: 'SvelteRender.Pkg16SpecialElements06.Ex.titles2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Ex.titles2

/-- info: 'SvelteRender.Pkg16SpecialElements06.Ex.r4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Ex.r4

/-- info: 'SvelteRender.Pkg16SpecialElements06.last_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.last_perm

/-- info: 'SvelteRender.Pkg16SpecialElements06.inv_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.inv_perm

/-- info: 'SvelteRender.Pkg16SpecialElements06.shown_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.shown_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.Fit.out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Fit.out

/-- info: 'SvelteRender.Pkg16SpecialElements06.Fit.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Fit.mono

/-- info: 'SvelteRender.Pkg16SpecialElements06.Fit.mark' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Fit.mark

/-- info: 'SvelteRender.Pkg16SpecialElements06.Made.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Made.seq

/-- info: 'SvelteRender.Pkg16SpecialElements06.mkTitles_made' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mkTitles_made

/-- info: 'SvelteRender.Pkg16SpecialElements06.frag_made' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.frag_made

/-- info: 'SvelteRender.Pkg16SpecialElements06.mkKeys_made' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mkKeys_made

/-- info: 'SvelteRender.Pkg16SpecialElements06.mkN_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mkN_made

/-- info: 'SvelteRender.Pkg16SpecialElements06.mkL_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mkL_made

/-- info: 'SvelteRender.Pkg16SpecialElements06.mkHeads_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mkHeads_made

/-- info: 'SvelteRender.Pkg16SpecialElements06.fit_keys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.fit_keys

/-- info: 'SvelteRender.Pkg16SpecialElements06.place_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.place_made

/-- info: 'SvelteRender.Pkg16SpecialElements06.Repl.split' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Repl.split

/-- info: 'SvelteRender.Pkg16SpecialElements06.Fit.block_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Fit.block_run

/-- info: 'SvelteRender.Pkg16SpecialElements06.Holds.block_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Holds.block_run

/-- info: 'SvelteRender.Pkg16SpecialElements06.Holds.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Holds.loop

/-- info: 'SvelteRender.Pkg16SpecialElements06.assigns_lab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.assigns_lab

/-- info: 'SvelteRender.Pkg16SpecialElements06.Holds.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Holds.mono

/-- info: 'SvelteRender.Pkg16SpecialElements06.Holds.flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Holds.flush

/-- info: 'SvelteRender.Pkg16SpecialElements06.Holds.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Holds.step

/-- info: 'SvelteRender.Pkg16SpecialElements06.holds_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.holds_mount

/-- info: 'SvelteRender.Pkg16SpecialElements06.flush_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.flush_shows

/-- info: 'SvelteRender.Pkg16SpecialElements06.pending_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.pending_append

/-- info: 'SvelteRender.Pkg16SpecialElements06.mem_pending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.mem_pending

/-- info: 'SvelteRender.Pkg16SpecialElements06.pending_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.pending_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.anchor_ids' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.anchor_ids

/-- info: 'SvelteRender.Pkg16SpecialElements06.pending_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.pending_sorted

/-- info: 'SvelteRender.Pkg16SpecialElements06.runs_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.runs_clean

/-- info: 'SvelteRender.Pkg16SpecialElements06.first_runs_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.first_runs_pending

/-- info: 'SvelteRender.Pkg16SpecialElements06.title_mount_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.title_mount_clean

/-- info: 'SvelteRender.Pkg16SpecialElements06.first_runs_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.first_runs_new

/-- info: 'SvelteRender.Pkg16SpecialElements06.Ex.late_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Ex.late_order

/-- info: 'SvelteRender.Pkg16SpecialElements06.Ex.other_tree_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements06.Ex.other_tree_last
