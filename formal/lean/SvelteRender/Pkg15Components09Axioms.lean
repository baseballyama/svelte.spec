/-
  Annex D.6 (SvelteRender): axiom audit of the package 15-components-09, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg15Components09*.lean` is listed here, in file order.
-/
import SvelteRender.Pkg15Components09Command
import SvelteRender.Pkg15Components09Examples

/-- info: 'SvelteRender.Pkg15Components09.insertBefore_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.insertBefore_at

/-- info: 'SvelteRender.Pkg15Components09.insertAll_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.insertAll_at

/-- info: 'SvelteRender.Pkg15Components09.split_first' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.split_first

/-- info: 'SvelteRender.Pkg15Components09.mem_insertBefore' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mem_insertBefore

/-- info: 'SvelteRender.Pkg15Components09.mem_insertAll' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mem_insertAll

/-- info: 'SvelteRender.Pkg15Components09.mem_addMissing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mem_addMissing

/-- info: 'SvelteRender.Pkg15Components09.addMissing_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.addMissing_same

/-- info: 'SvelteRender.Pkg15Components09.filter_insertBefore_out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.filter_insertBefore_out

/-- info: 'SvelteRender.Pkg15Components09.filter_insertBefore_in' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.filter_insertBefore_in

/-- info: 'SvelteRender.Pkg15Components09.filter_insertAll_out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.filter_insertAll_out

/-- info: 'SvelteRender.Pkg15Components09.filter_insertAll_in' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.filter_insertAll_in

/-- info: 'SvelteRender.Pkg15Components09.filter_addMissing_out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.filter_addMissing_out

/-- info: 'SvelteRender.Pkg15Components09.filter_addMissing_in' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.filter_addMissing_in

/-- info: 'SvelteRender.Pkg15Components09.weave_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.weave_perm

/-- info: 'SvelteRender.Pkg15Components09.mem_nodesS_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mem_nodesS_shown

/-- info: 'SvelteRender.Pkg15Components09.laySub_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.laySub_own

/-- info: 'SvelteRender.Pkg15Components09.laySubs_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.laySubs_own

/-- info: 'SvelteRender.Pkg15Components09.layBlocks_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.layBlocks_own

/-- info: 'SvelteRender.Pkg15Components09.layTrees_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.layTrees_own

/-- info: 'SvelteRender.Pkg15Components09.laySub_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.laySub_content

/-- info: 'SvelteRender.Pkg15Components09.laySubs_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.laySubs_content

/-- info: 'SvelteRender.Pkg15Components09.layBlocks_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.layBlocks_content

/-- info: 'SvelteRender.Pkg15Components09.layTrees_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.layTrees_content

/-- info: 'SvelteRender.Pkg15Components09.Nd.content_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Nd.content_of

/-- info: 'SvelteRender.Pkg15Components09.Nd.content_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Nd.content_ne

/-- info: 'SvelteRender.Pkg15Components09.Nd.of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Nd.of_unique

/-- info: 'SvelteRender.Pkg15Components09.Root.lay_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Root.lay_of

/-- info: 'SvelteRender.Pkg15Components09.Root.nodes_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Root.nodes_of

/-- info: 'SvelteRender.Pkg15Components09.move_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.move_out

/-- info: 'SvelteRender.Pkg15Components09.move_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.move_in

/-- info: 'SvelteRender.Pkg15Components09.lay_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.lay_nil

/-- info: 'SvelteRender.Pkg15Components09.nodes_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.nodes_nil

/-- info: 'SvelteRender.Pkg15Components09.move_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.move_mem

/-- info: 'SvelteRender.Pkg15Components09.move_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.move_same

/-- info: 'SvelteRender.Pkg15Components09.pass_playing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.pass_playing

/-- info: 'SvelteRender.Pkg15Components09.pass_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.pass_nil

/-- info: 'SvelteRender.Pkg15Components09.runOne_playing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.runOne_playing

/-- info: 'SvelteRender.Pkg15Components09.runOne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.runOne_nil

/-- info: 'SvelteRender.Pkg15Components09.runAll_playing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.runAll_playing

/-- info: 'SvelteRender.Pkg15Components09.runAll_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.runAll_nil

/-- info: 'SvelteRender.Pkg15Components09.round_playing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.round_playing

/-- info: 'SvelteRender.Pkg15Components09.round_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.round_nil

/-- info: 'SvelteRender.Pkg15Components09.flush_playing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.flush_playing

/-- info: 'SvelteRender.Pkg15Components09.flush_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.flush_nil

/-- info: 'SvelteRender.Pkg15Components09.act_roots' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.act_roots

/-- info: 'SvelteRender.Pkg15Components09.unmount_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.unmount_nil

/-- info: 'SvelteRender.Pkg15Components09.unmount_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.unmount_gone

/-- info: 'SvelteRender.Pkg15Components09.mount_playing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mount_playing

/-- info: 'SvelteRender.Pkg15Components09.next_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.next_of

/-- info: 'SvelteRender.Pkg15Components09.next_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.next_refl

/-- info: 'SvelteRender.Pkg15Components09.next_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.next_act

/-- info: 'SvelteRender.Pkg15Components09.next_unmount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.next_unmount

/-- info: 'SvelteRender.Pkg15Components09.next_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.next_finish

/-- info: 'SvelteRender.Pkg15Components09.next_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.next_flush

/-- info: 'SvelteRender.Pkg15Components09.mount_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mount_reach

/-- info: 'SvelteRender.Pkg15Components09.objOf_is' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.objOf_is

/-- info: 'SvelteRender.Pkg15Components09.filter_range'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.filter_range'

/-- info: 'SvelteRender.Pkg15Components09.objOf_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.objOf_none

/-- info: 'SvelteRender.Pkg15Components09.objOf_ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.objOf_ext

/-- info: 'SvelteRender.Pkg15Components09.Ext.le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Ext.le

/-- info: 'SvelteRender.Pkg15Components09.newObjs_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.newObjs_filter

/-- info: 'SvelteRender.Pkg15Components09.filter_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.filter_single

/-- info: 'SvelteRender.Pkg15Components09.findIdx?_filter_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.findIdx?_filter_nil

/-- info: 'SvelteRender.Pkg15Components09.Core.uniq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Core.uniq

/-- info: 'SvelteRender.Pkg15Components09.empty_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.empty_core

/-- info: 'SvelteRender.Pkg15Components09.moves_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.moves_cons

/-- info: 'SvelteRender.Pkg15Components09.moves_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.moves_out

/-- info: 'SvelteRender.Pkg15Components09.moves_without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.moves_without

/-- info: 'SvelteRender.Pkg15Components09.moves_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.moves_mem

/-- info: 'SvelteRender.Pkg15Components09.moves_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.moves_same

/-- info: 'SvelteRender.Pkg15Components09.Nexts.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Nexts.mem

/-- info: 'SvelteRender.Pkg15Components09.Nexts.nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Nexts.nodup

/-- info: 'SvelteRender.Pkg15Components09.flatMap_filter_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.flatMap_filter_one

/-- info: 'SvelteRender.Pkg15Components09.commit_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.commit_core

/-- info: 'SvelteRender.Pkg15Components09.ends_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.ends_step

/-- info: 'SvelteRender.Pkg15Components09.traverse_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.traverse_fst

/-- info: 'SvelteRender.Pkg15Components09.runEffects_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.runEffects_fst

/-- info: 'SvelteRender.Pkg15Components09.runEffects_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.runEffects_done

/-- info: 'SvelteRender.Pkg15Components09.batches_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.batches_ends

/-- info: 'SvelteRender.Pkg15Components09.batches_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.batches_some

/-- info: 'SvelteRender.Pkg15Components09.flush_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.flush_eq

/-- info: 'SvelteRender.Pkg15Components09.flush_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.flush_next

/-- info: 'SvelteRender.Pkg15Components09.mount_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mount_first

/-- info: 'SvelteRender.Pkg15Components09.newObjs_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.newObjs_first

/-- info: 'SvelteRender.Pkg15Components09.start_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.start_core

/-- info: 'SvelteRender.Pkg15Components09.Core.object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Core.object

/-- info: 'SvelteRender.Pkg15Components09.Core.root_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Core.root_obj

/-- info: 'SvelteRender.Pkg15Components09.lookup_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.lookup_mem

/-- info: 'SvelteRender.Pkg15Components09.mem_lookup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mem_lookup

/-- info: 'SvelteRender.Pkg15Components09.hit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.hit_iff

/-- info: 'SvelteRender.Pkg15Components09.isMounted_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.isMounted_snoc

/-- info: 'SvelteRender.Pkg15Components09.mtd_keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mtd_keep

/-- info: 'SvelteRender.Pkg15Components09.commit_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.commit_roots

/-- info: 'SvelteRender.Pkg15Components09.only_nexts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.only_nexts

/-- info: 'SvelteRender.Pkg15Components09.finish_nexts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.finish_nexts

/-- info: 'SvelteRender.Pkg15Components09.core_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.core_congr

/-- info: 'SvelteRender.Pkg15Components09.core_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.core_kids

/-- info: 'SvelteRender.Pkg15Components09.mem_adopt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mem_adopt

/-- info: 'SvelteRender.Pkg15Components09.Nd.of_srv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Nd.of_srv

/-- info: 'SvelteRender.Pkg15Components09.Nd.of_foreign' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Nd.of_foreign

/-- info: 'SvelteRender.Pkg15Components09.start_mtd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.start_mtd

/-- info: 'SvelteRender.Pkg15Components09.unmount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.unmount_eq

/-- info: 'SvelteRender.Pkg15Components09.step_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.step_ok

/-- info: 'SvelteRender.Pkg15Components09.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.run_ok

/-- info: 'SvelteRender.Pkg15Components09.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.reached

/-- info: 'SvelteRender.Pkg15Components09.nums_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.nums_append

/-- info: 'SvelteRender.Pkg15Components09.shown_nums' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.shown_nums

/-- info: 'SvelteRender.Pkg15Components09.filterMap_range'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.filterMap_range'

/-- info: 'SvelteRender.Pkg15Components09.shown_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.shown_all

/-- info: 'SvelteRender.Pkg15Components09.weave_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.weave_append

/-- info: 'SvelteRender.Pkg15Components09.layBlocks_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.layBlocks_append

/-- info: 'SvelteRender.Pkg15Components09.layBlocks_users' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.layBlocks_users

/-- info: 'SvelteRender.Pkg15Components09.runOps_made' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.runOps_made

/-- info: 'SvelteRender.Pkg15Components09.runScript_made' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.runScript_made

/-- info: 'SvelteRender.Pkg15Components09.range'_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.range'_split

/-- info: 'SvelteRender.Pkg15Components09.instE_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.instE_order

/-- info: 'SvelteRender.Pkg15Components09.instL_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.instL_order

/-- info: 'SvelteRender.Pkg15Components09.mount_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mount_content

/-- info: 'SvelteRender.Pkg15Components09.step_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.step_mount

/-- info: 'SvelteRender.Pkg15Components09.fresh_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.fresh_node

/-- info: 'SvelteRender.Pkg15Components09.mount_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mount_target

/-- info: 'SvelteRender.Pkg15Components09.mount_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mount_anchor

/-- info: 'SvelteRender.Pkg15Components09.shown_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.shown_doc

/-- info: 'SvelteRender.Pkg15Components09.flatMap_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.flatMap_key

/-- info: 'SvelteRender.Pkg15Components09.mounted_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mounted_root

/-- info: 'SvelteRender.Pkg15Components09.unmount_tears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.unmount_tears

/-- info: 'SvelteRender.Pkg15Components09.unmount_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.unmount_page

/-- info: 'SvelteRender.Pkg15Components09.unmount_destroys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.unmount_destroys

/-- info: 'SvelteRender.Pkg15Components09.unmount_onDestroy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.unmount_onDestroy

/-- info: 'SvelteRender.Pkg15Components09.unmount_promise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.unmount_promise

/-- info: 'SvelteRender.Pkg15Components09.unmount_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.unmount_pending

/-- info: 'SvelteRender.Pkg15Components09.unmount_not_mounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.unmount_not_mounted

/-- info: 'SvelteRender.Pkg15Components09.unmount_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.unmount_no_warning

/-- info: 'SvelteRender.Pkg15Components09.exports_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.exports_object

/-- info: 'SvelteRender.Pkg15Components09.exports_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.exports_distinct

/-- info: 'SvelteRender.Pkg15Components09.step_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.step_keeps

/-- info: 'SvelteRender.Pkg15Components09.start_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.start_returns

/-- info: 'SvelteRender.Pkg15Components09.mount_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mount_returns

/-- info: 'SvelteRender.Pkg15Components09.hydrate_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.hydrate_returns

/-- info: 'SvelteRender.Pkg15Components09.returned_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.returned_stays

/-- info: 'SvelteRender.Pkg15Components09.call_acts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.call_acts

/-- info: 'SvelteRender.Pkg15Components09.Arg.root_about' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Arg.root_about

/-- info: 'SvelteRender.Pkg15Components09.Arg.about_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.Arg.about_unique

/-- info: 'SvelteRender.Pkg15Components09.isMounted_without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.isMounted_without

/-- info: 'SvelteRender.Pkg15Components09.commit_without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.commit_without

/-- info: 'SvelteRender.Pkg15Components09.congr_without' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.congr_without

/-- info: 'SvelteRender.Pkg15Components09.only_about' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.only_about

/-- info: 'SvelteRender.Pkg15Components09.only_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.only_other

/-- info: 'SvelteRender.Pkg15Components09.obj_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.obj_exports

/-- info: 'SvelteRender.Pkg15Components09.filter_adopt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.filter_adopt

/-- info: 'SvelteRender.Pkg15Components09.start_without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.start_without

/-- info: 'SvelteRender.Pkg15Components09.other_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.other_of

/-- info: 'SvelteRender.Pkg15Components09.step_without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.step_without

/-- info: 'SvelteRender.Pkg15Components09.run_without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.run_without

/-- info: 'SvelteRender.Pkg15Components09.no_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.no_residue

/-- info: 'SvelteRender.Pkg15Components09.unmount_no_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.unmount_no_residue

/-- info: 'SvelteRender.Pkg15Components09.object_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.object_stays

/-- info: 'SvelteRender.Pkg15Components09.mount_possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.mount_possible

/-- info: 'SvelteRender.Pkg15Components09.unmount_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.unmount_returns

/-- info: 'SvelteRender.Pkg15Components09.gone_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components09.gone_clean
