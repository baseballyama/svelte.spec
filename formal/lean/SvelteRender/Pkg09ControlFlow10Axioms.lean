/-
  Annex D.6 (SvelteRender): axiom audit of the modules `Pkg09ControlFlow10*.lean`, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  the modules is listed here, in file order.
-/
import SvelteRender.Pkg09ControlFlow10
import SvelteRender.Pkg09ControlFlow10Inv
import SvelteRender.Pkg09ControlFlow10Steps
import SvelteRender.Pkg09ControlFlow10Slot
import SvelteRender.Pkg09ControlFlow10Ends
import SvelteRender.Pkg09ControlFlow10Flush
import SvelteRender.Pkg09ControlFlow10Reqs
import SvelteRender.Pkg09ControlFlow10After
import SvelteRender.Pkg09ControlFlow10Command
import SvelteRender.Pkg09ControlFlow10Examples

/-- info: 'SvelteRender.Pkg09ControlFlow10.upd_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.upd_slot

/-- info: 'SvelteRender.Pkg09ControlFlow10.Key.beq_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Key.beq_def

/-- info: 'SvelteRender.Pkg09ControlFlow10.Key.beq_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Key.beq_refl

/-- info: 'SvelteRender.Pkg09ControlFlow10.Key.beq_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Key.beq_symm

/-- info: 'SvelteRender.Pkg09ControlFlow10.Key.beq_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Key.beq_trans

/-- info: 'SvelteRender.Pkg09ControlFlow10.beq_false_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.beq_false_symm

/-- info: 'SvelteRender.Pkg09ControlFlow10.Distinct.eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Distinct.eq

/-- info: 'SvelteRender.Pkg09ControlFlow10.dedup_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.dedup_sub

/-- info: 'SvelteRender.Pkg09ControlFlow10.dedup_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.dedup_distinct

/-- info: 'SvelteRender.Pkg09ControlFlow10.dedup_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.dedup_self

/-- info: 'SvelteRender.Pkg09ControlFlow10.wants_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.wants_distinct

/-- info: 'SvelteRender.Pkg09ControlFlow10.sel_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sel_mem

/-- info: 'SvelteRender.Pkg09ControlFlow10.sel_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sel_some

/-- info: 'SvelteRender.Pkg09ControlFlow10.sel_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sel_none

/-- info: 'SvelteRender.Pkg09ControlFlow10.units_ofUnits' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.units_ofUnits

/-- info: 'SvelteRender.Pkg09ControlFlow10.ids_ofUnits' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.ids_ofUnits

/-- info: 'SvelteRender.Pkg09ControlFlow10.insertBy_perm' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.insertBy_perm

/-- info: 'SvelteRender.Pkg09ControlFlow10.sortBy_perm' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sortBy_perm

/-- info: 'SvelteRender.Pkg09ControlFlow10.arrange_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.arrange_perm

/-- info: 'SvelteRender.Pkg09ControlFlow10.insertBy_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.insertBy_sorted

/-- info: 'SvelteRender.Pkg09ControlFlow10.sortBy_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sortBy_sorted

/-- info: 'SvelteRender.Pkg09ControlFlow10.finished_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.finished_iff

/-- info: 'SvelteRender.Pkg09ControlFlow10.finished_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.finished_congr

/-- info: 'SvelteRender.Pkg09ControlFlow10.mem_sweep' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.mem_sweep

/-- info: 'SvelteRender.Pkg09ControlFlow10.sweep_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sweep_open

/-- info: 'SvelteRender.Pkg09ControlFlow10.sweep_perm' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sweep_perm

/-- info: 'SvelteRender.Pkg09ControlFlow10.Post.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Post.nil

/-- info: 'SvelteRender.Pkg09ControlFlow10.Post.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Post.lt

/-- info: 'SvelteRender.Pkg09ControlFlow10.Post.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Post.seq

/-- info: 'SvelteRender.Pkg09ControlFlow10.Post.cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Post.cons

/-- info: 'SvelteRender.Pkg09ControlFlow10.Post.new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Post.new

/-- info: 'SvelteRender.Pkg09ControlFlow10.Post.front' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Post.front

/-- info: 'SvelteRender.Pkg09ControlFlow10.Post.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Post.next

/-- info: 'SvelteRender.Pkg09ControlFlow10.Post.back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Post.back

/-- info: 'SvelteRender.Pkg09ControlFlow10.tOf_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.tOf_ids

/-- info: 'SvelteRender.Pkg09ControlFlow10.emit_nil' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.emit_nil

/-- info: 'SvelteRender.Pkg09ControlFlow10.instUnits_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.instUnits_post

/-- info: 'SvelteRender.Pkg09ControlFlow10.inst_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.inst_post

/-- info: 'SvelteRender.Pkg09ControlFlow10.resumed_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.resumed_node

/-- info: 'SvelteRender.Pkg09ControlFlow10.ids_units' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.ids_units

/-- info: 'SvelteRender.Pkg09ControlFlow10.updSlot_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.updSlot_post

/-- info: 'SvelteRender.Pkg09ControlFlow10.upd_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.upd_post

/-- info: 'SvelteRender.Pkg09ControlFlow10.goodU_ofUnits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.goodU_ofUnits

/-- info: 'SvelteRender.Pkg09ControlFlow10.goodU_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.goodU_units

/-- info: 'SvelteRender.Pkg09ControlFlow10.good_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.good_mono

/-- info: 'SvelteRender.Pkg09ControlFlow10.good_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.good_own

/-- info: 'SvelteRender.Pkg09ControlFlow10.Seg.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Seg.refl

/-- info: 'SvelteRender.Pkg09ControlFlow10.Seg.weak' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Seg.weak

/-- info: 'SvelteRender.Pkg09ControlFlow10.Seg.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Seg.trans

/-- info: 'SvelteRender.Pkg09ControlFlow10.Seg.after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Seg.after

/-- info: 'SvelteRender.Pkg09ControlFlow10.Seg.before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Seg.before

/-- info: 'SvelteRender.Pkg09ControlFlow10.updUnits_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.updUnits_keys

/-- info: 'SvelteRender.Pkg09ControlFlow10.updUnits_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.updUnits_unit

/-- info: 'SvelteRender.Pkg09ControlFlow10.distinct_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.distinct_map

/-- info: 'SvelteRender.Pkg09ControlFlow10.unitStep_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.unitStep_key

/-- info: 'SvelteRender.Pkg09ControlFlow10.updUnits_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.updUnits_from

/-- info: 'SvelteRender.Pkg09ControlFlow10.instUnits_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.instUnits_unit

/-- info: 'SvelteRender.Pkg09ControlFlow10.blocks_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.blocks_ids

/-- info: 'SvelteRender.Pkg09ControlFlow10.blocks_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.blocks_false

/-- info: 'SvelteRender.Pkg09ControlFlow10.blocks_units' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.blocks_units

/-- info: 'SvelteRender.Pkg09ControlFlow10.slotUpd_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.slotUpd_post

/-- info: 'SvelteRender.Pkg09ControlFlow10.slotUpd_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.slotUpd_sub

/-- info: 'SvelteRender.Pkg09ControlFlow10.frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.frozen

/-- info: 'SvelteRender.Pkg09ControlFlow10.frozen_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.frozen_from

/-- info: 'SvelteRender.Pkg09ControlFlow10.upd_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.upd_lift

/-- info: 'SvelteRender.Pkg09ControlFlow10.slotUpd_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.slotUpd_mid

/-- info: 'SvelteRender.Pkg09ControlFlow10.Units.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Units.next

/-- info: 'SvelteRender.Pkg09ControlFlow10.mem_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.mem_missing

/-- info: 'SvelteRender.Pkg09ControlFlow10.Seg.of_next' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Seg.of_next

/-- info: 'SvelteRender.Pkg09ControlFlow10.mid_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.mid_post

/-- info: 'SvelteRender.Pkg09ControlFlow10.slot_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.slot_unit

/-- info: 'SvelteRender.Pkg09ControlFlow10.slot_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.slot_new

/-- info: 'SvelteRender.Pkg09ControlFlow10.slot_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.slot_from

/-- info: 'SvelteRender.Pkg09ControlFlow10.perm_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.perm_distinct

/-- info: 'SvelteRender.Pkg09ControlFlow10.slot_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.slot_keys

/-- info: 'SvelteRender.Pkg09ControlFlow10.wants_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.wants_alone

/-- info: 'SvelteRender.Pkg09ControlFlow10.isItem_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.isItem_congr

/-- info: 'SvelteRender.Pkg09ControlFlow10.SlotOk.units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.SlotOk.units

/-- info: 'SvelteRender.Pkg09ControlFlow10.slot_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.slot_good

/-- info: 'SvelteRender.Pkg09ControlFlow10.units_on_ok' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.units_on_ok

/-- info: 'SvelteRender.Pkg09ControlFlow10.inst_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.inst_good

/-- info: 'SvelteRender.Pkg09ControlFlow10.upd_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.upd_good

/-- info: 'SvelteRender.Pkg09ControlFlow10.nodes_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.nodes_ids

/-- info: 'SvelteRender.Pkg09ControlFlow10.frame_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.frame_nodes

/-- info: 'SvelteRender.Pkg09ControlFlow10.upd_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.upd_frame

/-- info: 'SvelteRender.Pkg09ControlFlow10.endOf_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.endOf_on

/-- info: 'SvelteRender.Pkg09ControlFlow10.sweep_nodes' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sweep_nodes

/-- info: 'SvelteRender.Pkg09ControlFlow10.sweep_tOf' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sweep_tOf

/-- info: 'SvelteRender.Pkg09ControlFlow10.nodes_ofUnits' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.nodes_ofUnits

/-- info: 'SvelteRender.Pkg09ControlFlow10.tOf_ofUnits' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.tOf_ofUnits

/-- info: 'SvelteRender.Pkg09ControlFlow10.endN_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.endN_keep

/-- info: 'SvelteRender.Pkg09ControlFlow10.endUnits_eq' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.endUnits_eq

/-- info: 'SvelteRender.Pkg09ControlFlow10.endUnits_evs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.endUnits_evs

/-- info: 'SvelteRender.Pkg09ControlFlow10.Post.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Post.keep

/-- info: 'SvelteRender.Pkg09ControlFlow10.emit_emit' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.emit_emit

/-- info: 'SvelteRender.Pkg09ControlFlow10.endN_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.endN_post

/-- info: 'SvelteRender.Pkg09ControlFlow10.sweep_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sweep_ok

/-- info: 'SvelteRender.Pkg09ControlFlow10.endN_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.endN_good

/-- info: 'SvelteRender.Pkg09ControlFlow10.mount_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.mount_inv

/-- info: 'SvelteRender.Pkg09ControlFlow10.Inv.own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Inv.own

/-- info: 'SvelteRender.Pkg09ControlFlow10.flush_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.flush_post

/-- info: 'SvelteRender.Pkg09ControlFlow10.ends_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.ends_post

/-- info: 'SvelteRender.Pkg09ControlFlow10.step_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.step_post

/-- info: 'SvelteRender.Pkg09ControlFlow10.flush_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.flush_good

/-- info: 'SvelteRender.Pkg09ControlFlow10.step_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.step_inv

/-- info: 'SvelteRender.Pkg09ControlFlow10.run_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.run_inv

/-- info: 'SvelteRender.Pkg09ControlFlow10.Reach.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Reach.inv

/-- info: 'SvelteRender.Pkg09ControlFlow10.Reach.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Reach.step

/-- info: 'SvelteRender.Pkg09ControlFlow10.Reach.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Reach.run

/-- info: 'SvelteRender.Pkg09ControlFlow10.run_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.run_grows

/-- info: 'SvelteRender.Pkg09ControlFlow10.mem_blocks_ofUnits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.mem_blocks_ofUnits

/-- info: 'SvelteRender.Pkg09ControlFlow10.good_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.good_block

/-- info: 'SvelteRender.Pkg09ControlFlow10.good_vars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.good_vars

/-- info: 'SvelteRender.Pkg09ControlFlow10.units_disj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.units_disj

/-- info: 'SvelteRender.Pkg09ControlFlow10.units_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.units_nodup

/-- info: 'SvelteRender.Pkg09ControlFlow10.units_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.units_own

/-- info: 'SvelteRender.Pkg09ControlFlow10.mid_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.mid_events

/-- info: 'SvelteRender.Pkg09ControlFlow10.swept_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.swept_from

/-- info: 'SvelteRender.Pkg09ControlFlow10.slot_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.slot_selected

/-- info: 'SvelteRender.Pkg09ControlFlow10.slot_unselected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.slot_unselected

/-- info: 'SvelteRender.Pkg09ControlFlow10.slot_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.slot_created

/-- info: 'SvelteRender.Pkg09ControlFlow10.endN_frame' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.endN_frame

/-- info: 'SvelteRender.Pkg09ControlFlow10.blocks_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.blocks_any

/-- info: 'SvelteRender.Pkg09ControlFlow10.has_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.has_unit

/-- info: 'SvelteRender.Pkg09ControlFlow10.has_here' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.has_here

/-- info: 'SvelteRender.Pkg09ControlFlow10.has_next' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.has_next

/-- info: 'SvelteRender.Pkg09ControlFlow10.has_left' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.has_left

/-- info: 'SvelteRender.Pkg09ControlFlow10.has_right' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.has_right

/-- info: 'SvelteRender.Pkg09ControlFlow10.has_el' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.has_el

/-- info: 'SvelteRender.Pkg09ControlFlow10.has_slot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.has_slot

/-- info: 'SvelteRender.Pkg09ControlFlow10.has_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.has_ids

/-- info: 'SvelteRender.Pkg09ControlFlow10.finished_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.finished_not

/-- info: 'SvelteRender.Pkg09ControlFlow10.After.map' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.After.map

/-- info: 'SvelteRender.Pkg09ControlFlow10.upd_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.upd_waits

/-- info: 'SvelteRender.Pkg09ControlFlow10.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.bound

/-- info: 'SvelteRender.Pkg09ControlFlow10.shape_units' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.shape_units

/-- info: 'SvelteRender.Pkg09ControlFlow10.end_swept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.end_swept

/-- info: 'SvelteRender.Pkg09ControlFlow10.endN_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.endN_waits

/-- info: 'SvelteRender.Pkg09ControlFlow10.endN_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.endN_block

/-- info: 'SvelteRender.Pkg09ControlFlow10.mem_itemsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.mem_itemsOf

/-- info: 'SvelteRender.Pkg09ControlFlow10.keysDiffer_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.keysDiffer_none

/-- info: 'SvelteRender.Pkg09ControlFlow10.itemsOf_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.itemsOf_distinct

/-- info: 'SvelteRender.Pkg09ControlFlow10.wants_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.wants_items

/-- info: 'SvelteRender.Pkg09ControlFlow10.wants_items_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.wants_items_sub

/-- info: 'SvelteRender.Pkg09ControlFlow10.wants_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.wants_empty

/-- info: 'SvelteRender.Pkg09ControlFlow10.sel_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sel_item

/-- info: 'SvelteRender.Pkg09ControlFlow10.sel_no_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sel_no_item

/-- info: 'SvelteRender.Pkg09ControlFlow10.sel_no_fallback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sel_no_fallback

/-- info: 'SvelteRender.Pkg09ControlFlow10.hist_events' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.hist_events

/-- info: 'SvelteRender.Pkg09ControlFlow10.inst_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.inst_intro

/-- info: 'SvelteRender.Pkg09ControlFlow10.blocks_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.blocks_nodup

/-- info: 'SvelteRender.Pkg09ControlFlow10.news_eq' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.news_eq

/-- info: 'SvelteRender.Pkg09ControlFlow10.flush_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.flush_block

/-- info: 'SvelteRender.Pkg09ControlFlow10.block_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.block_shows

/-- info: 'SvelteRender.Pkg09ControlFlow10.unit_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.unit_kept

/-- info: 'SvelteRender.Pkg09ControlFlow10.unit_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.unit_removed

/-- info: 'SvelteRender.Pkg09ControlFlow10.unit_goes_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.unit_goes_on

/-- info: 'SvelteRender.Pkg09ControlFlow10.unit_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.unit_created

/-- info: 'SvelteRender.Pkg09ControlFlow10.new_after_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.new_after_old

/-- info: 'SvelteRender.Pkg09ControlFlow10.unit_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.unit_waits

/-- info: 'SvelteRender.Pkg09ControlFlow10.waits_there' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.waits_there

/-- info: 'SvelteRender.Pkg09ControlFlow10.unit_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.unit_ends

/-- info: 'SvelteRender.Pkg09ControlFlow10.instU_ofUnits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.instU_ofUnits

/-- info: 'SvelteRender.Pkg09ControlFlow10.instU_units' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.instU_units

/-- info: 'SvelteRender.Pkg09ControlFlow10.inst_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.inst_inst

/-- info: 'SvelteRender.Pkg09ControlFlow10.upd_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.upd_inst

/-- info: 'SvelteRender.Pkg09ControlFlow10.endN_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.endN_inst

/-- info: 'SvelteRender.Pkg09ControlFlow10.blocks_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.blocks_inst

/-- info: 'SvelteRender.Pkg09ControlFlow10.unit_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.unit_inst

/-- info: 'SvelteRender.Pkg09ControlFlow10.fresh_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.fresh_nodes

/-- info: 'SvelteRender.Pkg09ControlFlow10.good_texts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.good_texts

/-- info: 'SvelteRender.Pkg09ControlFlow10.flushed_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.flushed_reach

/-- info: 'SvelteRender.Pkg09ControlFlow10.leaving_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.leaving_after

/-- info: 'SvelteRender.Pkg09ControlFlow10.on_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.on_key

/-- info: 'SvelteRender.Pkg09ControlFlow10.keys_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.keys_distinct

/-- info: 'SvelteRender.Pkg09ControlFlow10.alone_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.alone_removed

/-- info: 'SvelteRender.Pkg09ControlFlow10.selected_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.selected_kept

/-- info: 'SvelteRender.Pkg09ControlFlow10.selected_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.selected_created

/-- info: 'SvelteRender.Pkg09ControlFlow10.shown_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.shown_selected

/-- info: 'SvelteRender.Pkg09ControlFlow10.sel_of_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.sel_of_not

/-- info: 'SvelteRender.Pkg09ControlFlow10.firstTruthy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.firstTruthy_iff

/-- info: 'SvelteRender.Pkg09ControlFlow10.if_wants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.if_wants

/-- info: 'SvelteRender.Pkg09ControlFlow10.if_not_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.if_not_item

/-- info: 'SvelteRender.Pkg09ControlFlow10.if_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.if_switch

/-- info: 'SvelteRender.Pkg09ControlFlow10.if_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.if_resume

/-- info: 'SvelteRender.Pkg09ControlFlow10.mem_tOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.mem_tOf

/-- info: 'SvelteRender.Pkg09ControlFlow10.elsOf_sub' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.elsOf_sub

/-- info: 'SvelteRender.Pkg09ControlFlow10.elsOf_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.elsOf_unique

/-- info: 'SvelteRender.Pkg09ControlFlow10.mem_tOf_el' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.mem_tOf_el

/-- info: 'SvelteRender.Pkg09ControlFlow10.elsOf_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.elsOf_false

/-- info: 'SvelteRender.Pkg09ControlFlow10.direct_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.direct_iff

/-- info: 'SvelteRender.Pkg09ControlFlow10.if_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.if_local

/-- info: 'SvelteRender.Pkg09ControlFlow10.key_wants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.key_wants

/-- info: 'SvelteRender.Pkg09ControlFlow10.key_not_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.key_not_item

/-- info: 'SvelteRender.Pkg09ControlFlow10.key_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.key_resume

/-- info: 'SvelteRender.Pkg09ControlFlow10.key_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.key_transition

/-- info: 'SvelteRender.Pkg09ControlFlow10.fallback_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.fallback_eq

/-- info: 'SvelteRender.Pkg09ControlFlow10.each_fallback_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.each_fallback_shows

/-- info: 'SvelteRender.Pkg09ControlFlow10.shown_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.shown_scope

/-- info: 'SvelteRender.Pkg09ControlFlow10.each_fallback_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.each_fallback_removed

/-- info: 'SvelteRender.Pkg09ControlFlow10.each_fallback_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.each_fallback_resume

/-- info: 'SvelteRender.Pkg09ControlFlow10.item_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.item_removed

/-- info: 'SvelteRender.Pkg09ControlFlow10.keyed_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.keyed_remove

/-- info: 'SvelteRender.Pkg09ControlFlow10.keyed_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.keyed_resume

/-- info: 'SvelteRender.Pkg09ControlFlow10.unkeyed_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.unkeyed_shrink

/-- info: 'SvelteRender.Pkg09ControlFlow10.unkeyed_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.unkeyed_resume

/-- info: 'SvelteRender.Pkg09ControlFlow10.each_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.each_remove

/-- info: 'SvelteRender.Pkg09ControlFlow10.Quiet.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Quiet.refl

/-- info: 'SvelteRender.Pkg09ControlFlow10.Quiet.trans' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Quiet.trans

/-- info: 'SvelteRender.Pkg09ControlFlow10.Quiet.emit' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Quiet.emit

/-- info: 'SvelteRender.Pkg09ControlFlow10.Quiet.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Quiet.next

/-- info: 'SvelteRender.Pkg09ControlFlow10.instUnits_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.instUnits_quiet

/-- info: 'SvelteRender.Pkg09ControlFlow10.inst_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.inst_quiet

/-- info: 'SvelteRender.Pkg09ControlFlow10.upd_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.upd_quiet

/-- info: 'SvelteRender.Pkg09ControlFlow10.endN_ended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.endN_ended

/-- info: 'SvelteRender.Pkg09ControlFlow10.ended_by' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.ended_by

/-- info: 'SvelteRender.Pkg09ControlFlow10.leaving_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.leaving_waits

/-- info: 'SvelteRender.Pkg09ControlFlow10.endN_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.endN_back

/-- info: 'SvelteRender.Pkg09ControlFlow10.shown_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.shown_stays

/-- info: 'SvelteRender.Pkg09ControlFlow10.if_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.if_shows

/-- info: 'SvelteRender.Pkg09ControlFlow10.Ex.W_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Ex.W_reach

/-- info: 'SvelteRender.Pkg09ControlFlow10.Ex.getD_mem' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Ex.getD_mem

/-- info: 'SvelteRender.Pkg09ControlFlow10.Ex.flushed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteRender.Pkg09ControlFlow10.Ex.flushed
