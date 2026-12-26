/-
  Annex D.6 (SvelteRender), work package 11-bindings-07: the axioms that each theorem of the package depends on.
  The build fails when one depends on another axiom.
-/
import SvelteRender.Pkg11Bindings07Examples

namespace SvelteRender.Pkg11Bindings07

/-- info: 'SvelteRender.Pkg11Bindings07.resolve_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms resolve_suffix

/-- info: 'SvelteRender.Pkg11Bindings07.Contributes.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Contributes.lift

/-- info: 'SvelteRender.Pkg11Bindings07.Contributes.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Contributes.nonempty

/-- info: 'SvelteRender.Pkg11Bindings07.contrib_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms contrib_cons

/-- info: 'SvelteRender.Pkg11Bindings07.contrib_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms contrib_sound

/-- info: 'SvelteRender.Pkg11Bindings07.contrib_expr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms contrib_expr

/-- info: 'SvelteRender.Pkg11Bindings07.contrib_coll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms contrib_coll

/-- info: 'SvelteRender.Pkg11Bindings07.mem_contrib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_contrib

/-- info: 'SvelteRender.Pkg11Bindings07.Contributes.encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Contributes.encloses

/-- info: 'SvelteRender.Pkg11Bindings07.contrib_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms contrib_none

/-- info: 'SvelteRender.Pkg11Bindings07.contrib_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms contrib_skip

/-- info: 'SvelteRender.Pkg11Bindings07.contrib_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms contrib_congr

/-- info: 'SvelteRender.Pkg11Bindings07.refs_of_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refs_of_binds

/-- info: 'SvelteRender.Pkg11Bindings07.SameStatic.contrib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SameStatic.contrib

/-- info: 'SvelteRender.Pkg11Bindings07.key_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms key_eq_iff

/-- info: 'SvelteRender.Pkg11Bindings07.look_insert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms look_insert

/-- info: 'SvelteRender.Pkg11Bindings07.pend_insert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms pend_insert

/-- info: 'SvelteRender.Pkg11Bindings07.keys_insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms keys_insert

/-- info: 'SvelteRender.Pkg11Bindings07.find_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms find_map

/-- info: 'SvelteRender.Pkg11Bindings07.look_filter' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms look_filter

/-- info: 'SvelteRender.Pkg11Bindings07.pend_filter' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms pend_filter

/-- info: 'SvelteRender.Pkg11Bindings07.look_inserts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms look_inserts

/-- info: 'SvelteRender.Pkg11Bindings07.pend_inserts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pend_inserts

/-- info: 'SvelteRender.Pkg11Bindings07.keys_inserts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms keys_inserts

/-- info: 'SvelteRender.Pkg11Bindings07.look_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms look_of_mem

/-- info: 'SvelteRender.Pkg11Bindings07.mem_of_look' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms mem_of_look

/-- info: 'SvelteRender.Pkg11Bindings07.uniq_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms uniq_eq

/-- info: 'SvelteRender.Pkg11Bindings07.find_uid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms find_uid

/-- info: 'SvelteRender.Pkg11Bindings07.mem_docOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_docOrder

/-- info: 'SvelteRender.Pkg11Bindings07.docOrder_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms docOrder_nodup

/-- info: 'SvelteRender.Pkg11Bindings07.isIn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isIn_iff

/-- info: 'SvelteRender.Pkg11Bindings07.stays_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stays_iff

/-- info: 'SvelteRender.Pkg11Bindings07.inv_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inv_start

/-- info: 'SvelteRender.Pkg11Bindings07.look_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms look_render

/-- info: 'SvelteRender.Pkg11Bindings07.inv_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inv_render

/-- info: 'SvelteRender.Pkg11Bindings07.look_micro' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms look_micro

/-- info: 'SvelteRender.Pkg11Bindings07.look_micro_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms look_micro_perm

/-- info: 'SvelteRender.Pkg11Bindings07.inv_micro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inv_micro

/-- info: 'SvelteRender.Pkg11Bindings07.toggle_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms toggle_frame

/-- info: 'SvelteRender.Pkg11Bindings07.inv_of_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inv_of_frame

/-- info: 'SvelteRender.Pkg11Bindings07.inv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inv_step

/-- info: 'SvelteRender.Pkg11Bindings07.inv_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inv_run

/-- info: 'SvelteRender.Pkg11Bindings07.run_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_inv

/-- info: 'SvelteRender.Pkg11Bindings07.Inv.look_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Inv.look_mem

/-- info: 'SvelteRender.Pkg11Bindings07.Inv.share' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Inv.share

/-- info: 'SvelteRender.Pkg11Bindings07.share_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms share_iff

/-- info: 'SvelteRender.Pkg11Bindings07.group_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms group_identity

/-- info: 'SvelteRender.Pkg11Bindings07.group_outside_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms group_outside_each

/-- info: 'SvelteRender.Pkg11Bindings07.each_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms each_item

/-- info: 'SvelteRender.Pkg11Bindings07.dedup_sublist' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms dedup_sublist

/-- info: 'SvelteRender.Pkg11Bindings07.dedup_pairwise' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms dedup_pairwise

/-- info: 'SvelteRender.Pkg11Bindings07.dedup_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dedup_covers

/-- info: 'SvelteRender.Pkg11Bindings07.gvOf_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gvOf_mem

/-- info: 'SvelteRender.Pkg11Bindings07.toggle_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms toggle_box

/-- info: 'SvelteRender.Pkg11Bindings07.no_duplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_duplicates

/-- info: 'SvelteRender.Pkg11Bindings07.toggle_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms toggle_congr

/-- info: 'SvelteRender.Pkg11Bindings07.per_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms per_instance

/-- info: 'SvelteRender.Pkg11Bindings07.member_removal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_removal

/-- info: 'SvelteRender.Pkg11Bindings07.pos_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pos_cons

/-- info: 'SvelteRender.Pkg11Bindings07.pos_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pos_mono

/-- info: 'SvelteRender.Pkg11Bindings07.pos_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pos_inj

/-- info: 'SvelteRender.Pkg11Bindings07.sort_members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sort_members

/-- info: 'SvelteRender.Pkg11Bindings07.sublist_filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms sublist_filter

/-- info: 'SvelteRender.Pkg11Bindings07.tidy_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tidy_render

/-- info: 'SvelteRender.Pkg11Bindings07.tidy_micro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tidy_micro

/-- info: 'SvelteRender.Pkg11Bindings07.tidy_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tidy_run

/-- info: 'SvelteRender.Pkg11Bindings07.pend_micro' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pend_micro

/-- info: 'SvelteRender.Pkg11Bindings07.run_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_append

/-- info: 'SvelteRender.Pkg11Bindings07.pend_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pend_render

/-- info: 'SvelteRender.Pkg11Bindings07.group_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms group_order

/-- info: 'SvelteRender.Pkg11Bindings07.Cmd.svzLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cmd.svzLaws

end SvelteRender.Pkg11Bindings07
