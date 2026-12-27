/-
  Annex D.1, package 07-reactivity-11 (sec-teardown-view, reactivity.inv.teardown-view): axiom audit of
  the theorems of `Pkg07Reactivity11*.lean`. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example
  `sorryAx`. The checks of `Pkg07Reactivity11Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg07Reactivity11Examples
import SvelteReactivity.Pkg07Reactivity11Command

/-- info: 'SvelteReactivity.Pkg07Reactivity11.tr_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.tr_append

/-- info: 'SvelteReactivity.Pkg07Reactivity11.tr_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.tr_snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Valid.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Valid.nil

/-- info: 'SvelteReactivity.Pkg07Reactivity11.snocInd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.snocInd

/-- info: 'SvelteReactivity.Pkg07Reactivity11.snoc_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.snoc_split

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Valid.snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Valid.snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Valid.prefix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Valid.prefix

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Rel.hd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Rel.hd

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Rel.hdLt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Rel.hdLt

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Rel.shape' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Rel.shape

/-- info: 'SvelteReactivity.Pkg07Reactivity11.vals2_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.vals2_out

/-- info: 'SvelteReactivity.Pkg07Reactivity11.reads_snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.reads_snoc

/-- info: 'SvelteReactivity.Pkg07Reactivity11.known_top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.known_top

/-- info: 'SvelteReactivity.Pkg07Reactivity11.viewSrc_base' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.viewSrc_base

/-- info: 'SvelteReactivity.Pkg07Reactivity11.read_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.read_good

/-- info: 'SvelteReactivity.Pkg07Reactivity11.ensure_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.ensure_good

/-- info: 'SvelteReactivity.Pkg07Reactivity11.ensure_cur' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.ensure_cur

/-- info: 'SvelteReactivity.Pkg07Reactivity11.ensure_val' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.ensure_val

/-- info: 'SvelteReactivity.Pkg07Reactivity11.store_fields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.store_fields

/-- info: 'SvelteReactivity.Pkg07Reactivity11.store_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.store_known

/-- info: 'SvelteReactivity.Pkg07Reactivity11.mark2_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.mark2_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity11.prev_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.prev_write

/-- info: 'SvelteReactivity.Pkg07Reactivity11.sts_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.sts_now

/-- info: 'SvelteReactivity.Pkg07Reactivity11.write_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.write_good

/-- info: 'SvelteReactivity.Pkg07Reactivity11.out_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.out_rel

/-- info: 'SvelteReactivity.Pkg07Reactivity11.fset_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.fset_self

/-- info: 'SvelteReactivity.Pkg07Reactivity11.tdWrite_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.tdWrite_good

/-- info: 'SvelteReactivity.Pkg07Reactivity11.unset_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.unset_good

/-- info: 'SvelteReactivity.Pkg07Reactivity11.closeF_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.closeF_good

/-- info: 'SvelteReactivity.Pkg07Reactivity11.openF_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.openF_good

/-- info: 'SvelteReactivity.Pkg07Reactivity11.nextB_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.nextB_good

/-- info: 'SvelteReactivity.Pkg07Reactivity11.init_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.init_good

/-- info: 'SvelteReactivity.Pkg07Reactivity11.run_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.run_good

/-- info: 'SvelteReactivity.Pkg07Reactivity11.lvl_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.lvl_append

/-- info: 'SvelteReactivity.Pkg07Reactivity11.lvl_shift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.lvl_shift

/-- info: 'SvelteReactivity.Pkg07Reactivity11.lvl_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.lvl_zero

/-- info: 'SvelteReactivity.Pkg07Reactivity11.mem_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.mem_own

/-- info: 'SvelteReactivity.Pkg07Reactivity11.own_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.own_mem

/-- info: 'SvelteReactivity.Pkg07Reactivity11.own_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.own_cons

/-- info: 'SvelteReactivity.Pkg07Reactivity11.out_shape' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.out_shape

/-- info: 'SvelteReactivity.Pkg07Reactivity11.stay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.stay

/-- info: 'SvelteReactivity.Pkg07Reactivity11.num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.num

/-- info: 'SvelteReactivity.Pkg07Reactivity11.nb_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.nb_mono

/-- info: 'SvelteReactivity.Pkg07Reactivity11.mem_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.mem_batch

/-- info: 'SvelteReactivity.Pkg07Reactivity11.before_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.before_append

/-- info: 'SvelteReactivity.Pkg07Reactivity11.before_new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.before_new

/-- info: 'SvelteReactivity.Pkg07Reactivity11.since_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.since_append

/-- info: 'SvelteReactivity.Pkg07Reactivity11.sts_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.sts_before

/-- info: 'SvelteReactivity.Pkg07Reactivity11.sts_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.sts_append

/-- info: 'SvelteReactivity.Pkg07Reactivity11.wrs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.wrs_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity11.ents_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.ents_length

/-- info: 'SvelteReactivity.Pkg07Reactivity11.split_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.split_len

/-- info: 'SvelteReactivity.Pkg07Reactivity11.lvl_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.lvl_valid

/-- info: 'SvelteReactivity.Pkg07Reactivity11.proc_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.proc_ge

/-- info: 'SvelteReactivity.Pkg07Reactivity11.open_ents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.open_ents

/-- info: 'SvelteReactivity.Pkg07Reactivity11.split3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.split3

/-- info: 'SvelteReactivity.Pkg07Reactivity11.at_event' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.at_event

/-- info: 'SvelteReactivity.Pkg07Reactivity11.next_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.next_gt

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Undone.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Undone.sound

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Undone.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Undone.unique

/-- info: 'SvelteReactivity.Pkg07Reactivity11.open_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.open_split

/-- info: 'SvelteReactivity.Pkg07Reactivity11.last_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.last_event

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Undone.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Undone.total

/-- info: 'SvelteReactivity.Pkg07Reactivity11.linkAll_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.linkAll_known

/-- info: 'SvelteReactivity.Pkg07Reactivity11.now_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.now_quiet

/-- info: 'SvelteReactivity.Pkg07Reactivity11.now_initial' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.now_initial

/-- info: 'SvelteReactivity.Pkg07Reactivity11.now_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.now_last

/-- info: 'SvelteReactivity.Pkg07Reactivity11.now_quiet_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.now_quiet_append

/-- info: 'SvelteReactivity.Pkg07Reactivity11.before_since' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.before_since

/-- info: 'SvelteReactivity.Pkg07Reactivity11.now_before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.now_before

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Undone.inFlush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Undone.inFlush

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Sees.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Sees.unique

/-- info: 'SvelteReactivity.Pkg07Reactivity11.seen_sees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.seen_sees

/-- info: 'SvelteReactivity.Pkg07Reactivity11.teardown_view_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.teardown_view_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity11.run_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.run_valid

/-- info: 'SvelteReactivity.Pkg07Reactivity11.teardown_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.teardown_outside

/-- info: 'SvelteReactivity.Pkg07Reactivity11.open_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.open_unique

/-- info: 'SvelteReactivity.Pkg07Reactivity11.lvl_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.lvl_none

/-- info: 'SvelteReactivity.Pkg07Reactivity11.cur_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.cur_batch

/-- info: 'SvelteReactivity.Pkg07Reactivity11.split_since' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.split_since

/-- info: 'SvelteReactivity.Pkg07Reactivity11.quiet_since' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.quiet_since

/-- info: 'SvelteReactivity.Pkg07Reactivity11.mem_since' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.mem_since

/-- info: 'SvelteReactivity.Pkg07Reactivity11.only_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.only_quiet

/-- info: 'SvelteReactivity.Pkg07Reactivity11.first_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.first_only

/-- info: 'SvelteReactivity.Pkg07Reactivity11.later_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.later_facts

/-- info: 'SvelteReactivity.Pkg07Reactivity11.two_splits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.two_splits

/-- info: 'SvelteReactivity.Pkg07Reactivity11.later_unwritten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.later_unwritten

/-- info: 'SvelteReactivity.Pkg07Reactivity11.later_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.later_only

/-- info: 'SvelteReactivity.Pkg07Reactivity11.teardown_previous_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.teardown_previous_values

/-- info: 'SvelteReactivity.Pkg07Reactivity11.teardown_own_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.teardown_own_writes

/-- info: 'SvelteReactivity.Pkg07Reactivity11.teardown_write_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.teardown_write_now

/-- info: 'SvelteReactivity.Pkg07Reactivity11.teardown_view_batches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.teardown_view_batches

/-- info: 'SvelteReactivity.Pkg07Reactivity11.nested_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.nested_first

/-- info: 'SvelteReactivity.Pkg07Reactivity11.effect_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.effect_write

/-- info: 'SvelteReactivity.Pkg07Reactivity11.nested_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.nested_after

/-- info: 'SvelteReactivity.Pkg07Reactivity11.machine_teardown_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.machine_teardown_view

/-- info: 'SvelteReactivity.Pkg07Reactivity11.program_teardown_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.program_teardown_view

/-- info: 'SvelteReactivity.Pkg07Reactivity11.callTd_read' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.callTd_read

/-- info: 'SvelteReactivity.Pkg07Reactivity11.SameDeps.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.SameDeps.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity11.SameDeps.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.SameDeps.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity11.mod_status' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.mod_status

/-- info: 'SvelteReactivity.Pkg07Reactivity11.ensure_ds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.ensure_ds

/-- info: 'SvelteReactivity.Pkg07Reactivity11.store_ds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.store_ds

/-- info: 'SvelteReactivity.Pkg07Reactivity11.tdWrite_ds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.tdWrite_ds

/-- info: 'SvelteReactivity.Pkg07Reactivity11.schedule_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.schedule_same

/-- info: 'SvelteReactivity.Pkg07Reactivity11.markOne_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.markOne_same

/-- info: 'SvelteReactivity.Pkg07Reactivity11.recordWrite_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.recordWrite_same

/-- info: 'SvelteReactivity.Pkg07Reactivity11.set_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.set_same

/-- info: 'SvelteReactivity.Pkg07Reactivity11.teardown_records_nothing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.teardown_records_nothing

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Cmd.cut_below' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Cmd.cut_below

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Ex.g_acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Ex.g_acyclic

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Ex.g_std' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Ex.g_std

/-- info: 'SvelteReactivity.Pkg07Reactivity11.Ex.later_log' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity11.Ex.later_log
