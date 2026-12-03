/-
  Annex D.1, reactivity values: axiom audit (sec-annex-d-lean-values-ext). Each `#guard_msgs`
  fails the build if a theorem of the files `Values*.lean` depends on anything beyond Lean's
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The list
  covers every theorem of those files (structure projections and the lemmas that Lean generates
  are left out).
-/
import SvelteReactivity.ValuesProofs
import SvelteReactivity.ValuesDerived
import SvelteReactivity.ValuesRuntime
import SvelteReactivity.ValuesExamples
import SvelteReactivity.ValuesCommand
import SvelteReactivity.ValuesDefects
import SvelteReactivity.ValuesFlush
import SvelteReactivity.ValuesTree

open SvelteReactivity.Values

/-- info: 'SvelteReactivity.Values.jsEq_obj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.jsEq_obj

/-- info: 'SvelteReactivity.Values.jsEq_obj_prim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.jsEq_obj_prim

/-- info: 'SvelteReactivity.Values.σset_same_obj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.σset_same_obj

/-- info: 'SvelteReactivity.Values.σset_other_obj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.σset_other_obj

/-- info: 'SvelteReactivity.Values.valEq_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.valEq_cases

/-- info: 'SvelteReactivity.Values.σset_signed_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.σset_signed_zero

/-- info: 'SvelteReactivity.Values.std_iff_no_signed_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.std_iff_no_signed_zero

/-- info: 'SvelteReactivity.Values.no_lost_updates_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.no_lost_updates_strict

/-- info: 'SvelteReactivity.Values.primO_signedZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.primO_signedZero

/-- info: 'SvelteReactivity.Values.runActs_reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.runActs_reachable

/-- info: 'SvelteReactivity.Values.set_src_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.set_src_val

/-- info: 'SvelteReactivity.Values.σset_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.σset_create

/-- info: 'SvelteReactivity.Values.runAct_src_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.runAct_src_val

/-- info: 'SvelteReactivity.Values.runActs_src_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.runActs_src_val

/-- info: 'SvelteReactivity.Values.BStep.reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.BStep.reachable

/-- info: 'SvelteReactivity.Values.xreach_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.xreach_base

/-- info: 'SvelteReactivity.Values.perform_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.perform_val

/-- info: 'SvelteReactivity.Values.xno_lost_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.xno_lost_updates

/-- info: 'SvelteReactivity.Values.xconsistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.xconsistency

/-- info: 'SvelteReactivity.Values.xdirty_scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.xdirty_scheduled

/-- info: 'SvelteReactivity.Values.xlifecycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.xlifecycle

/-- info: 'SvelteReactivity.Values.gets_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.gets_append

/-- info: 'SvelteReactivity.Values.sets_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.sets_append

/-- info: 'SvelteReactivity.Values.Creates.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Creates.nil

/-- info: 'SvelteReactivity.Values.Creates.append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Creates.append

/-- info: 'SvelteReactivity.Values.Creates.mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.Values.Creates.mono

/-- info: 'SvelteReactivity.Values.Creates.gets' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Creates.gets

/-- info: 'SvelteReactivity.Values.Creates.sets' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Creates.sets

/-- info: 'SvelteReactivity.Values.applyσ_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.applyσ_append

/-- info: 'SvelteReactivity.Values.Creates.applyσ_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Creates.applyσ_lt

/-- info: 'SvelteReactivity.Values.val_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.val_append

/-- info: 'SvelteReactivity.Values.Ext.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Ext.refl

/-- info: 'SvelteReactivity.Values.Ext.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Ext.trans

/-- info: 'SvelteReactivity.Values.Ext.newSrc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Ext.newSrc

/-- info: 'SvelteReactivity.Values.Ext.read' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Ext.read

/-- info: 'SvelteReactivity.Values.Ext.write' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Ext.write

/-- info: 'SvelteReactivity.Values.Ext.alloc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Ext.alloc

/-- info: 'SvelteReactivity.Values.Ext.addSource' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Ext.addSource

/-- info: 'SvelteReactivity.Values.Ext.of_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Ext.of_append

/-- info: 'SvelteReactivity.Values.Ext.proxify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Ext.proxify

/-- info: 'SvelteReactivity.Values.proxify_acts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.proxify_acts

/-- info: 'SvelteReactivity.Values.Grow.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Grow.refl

/-- info: 'SvelteReactivity.Values.Grow.heap_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Grow.heap_lt

/-- info: 'SvelteReactivity.Values.Grow.proxify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Grow.proxify

/-- info: 'SvelteReactivity.Values.proxify_prim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.proxify_prim

/-- info: 'SvelteReactivity.Values.proxify_proxy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.proxify_proxy

/-- info: 'SvelteReactivity.Values.proxify_opaque' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.proxify_opaque

/-- info: 'SvelteReactivity.Values.proxify_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.proxify_plain

/-- info: 'SvelteReactivity.Values.srcOf_append_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.srcOf_append_none

/-- info: 'SvelteReactivity.Values.srcOf_append_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.srcOf_append_some

/-- info: 'SvelteReactivity.Values.pget_src' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.pget_src

/-- info: 'SvelteReactivity.Values.proxyAt_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.proxyAt_lt

/-- info: 'SvelteReactivity.Values.createProp_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.createProp_spec

/-- info: 'SvelteReactivity.Values.pget_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.pget_spec

/-- info: 'SvelteReactivity.Values.proxyAt_acts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.proxyAt_acts

/-- info: 'SvelteReactivity.Values.pget_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.pget_stable

/-- info: 'SvelteReactivity.Values.pset_tail' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.pset_tail

/-- info: 'SvelteReactivity.Values.pset_present' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.pset_present

/-- info: 'SvelteReactivity.Values.pset_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.pset_absent

/-- info: 'SvelteReactivity.Values.pdelete_src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.pdelete_src

/-- info: 'SvelteReactivity.Values.pownKeys_gets' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.pownKeys_gets

/-- info: 'SvelteReactivity.Values.fget_src' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.fget_src

/-- info: 'SvelteReactivity.Values.fieldSet_src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.fieldSet_src

/-- info: 'SvelteReactivity.Values.snapshot_prim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.snapshot_prim

/-- info: 'SvelteReactivity.Values.set_live' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.Values.set_live

/-- info: 'SvelteReactivity.Values.set_effDependsOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.set_effDependsOn

/-- info: 'SvelteReactivity.Values.perform_set_present' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.perform_set_present

/-- info: 'SvelteReactivity.Values.xset_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.xset_schedules

/-- info: 'SvelteReactivity.Values.xset_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.xset_exact

/-- info: 'SvelteReactivity.Values.perform_delete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.perform_delete

/-- info: 'SvelteReactivity.Values.xdelete_schedules_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.xdelete_schedules_keys

/-- info: 'SvelteReactivity.Values.written_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.written_append

/-- info: 'SvelteReactivity.Values.runAct_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.runAct_exact

/-- info: 'SvelteReactivity.Values.runActs_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.runActs_exact

/-- info: 'SvelteReactivity.Values.xperform_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.xperform_exact

/-- info: 'SvelteReactivity.Values.effDependsOn_only' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.Values.effDependsOn_only

/-- info: 'SvelteReactivity.Values.DFn.run_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DFn.run_congr

/-- info: 'SvelteReactivity.Values.DFn.deps_sub_allReads' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DFn.deps_sub_allReads

/-- info: 'SvelteReactivity.Values.DFn.deps_eq_allReads' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DFn.deps_eq_allReads

/-- info: 'SvelteReactivity.Values.DSys.update_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.update_runs

/-- info: 'SvelteReactivity.Values.DSys.update_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.update_clean

/-- info: 'SvelteReactivity.Values.DSys.get_clean' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.get_clean

/-- info: 'SvelteReactivity.Values.DSys.get_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.get_get

/-- info: 'SvelteReactivity.Values.DSys.untrack_not_dep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.untrack_not_dep

/-- info: 'SvelteReactivity.Values.DSys.untrack_read_not_dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.untrack_read_not_dep

/-- info: 'SvelteReactivity.Values.DSys.update_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.update_inv

/-- info: 'SvelteReactivity.Values.DSys.reach_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.reach_inv

/-- info: 'SvelteReactivity.Values.DSys.get_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.get_consistent

/-- info: 'SvelteReactivity.Values.DSys.assign_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.assign_clean

/-- info: 'SvelteReactivity.Values.DSys.assign_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.assign_get

/-- info: 'SvelteReactivity.Values.DSys.override_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.override_reset

/-- info: 'SvelteReactivity.Values.DSys.update_keeps_equal' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.update_keeps_equal

/-- info: 'SvelteReactivity.Values.DSys.get_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.DSys.get_error

/-- info: 'SvelteReactivity.Values.SDer.get_memo' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.SDer.get_memo

/-- info: 'SvelteReactivity.Values.SDer.get_assigned' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.SDer.get_assigned

/-- info: 'SvelteReactivity.Values.SDer.get_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.SDer.get_error

/-- info: 'SvelteReactivity.Values.SDer.get_outside' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.SDer.get_outside

/-- info: 'SvelteReactivity.Values.tracking_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.tracking_spec

/-- info: 'SvelteReactivity.Values.abort_same_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.abort_same_run

/-- info: 'SvelteReactivity.Values.abort_rerun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.abort_rerun

/-- info: 'SvelteReactivity.Values.abort_destroy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.abort_destroy

/-- info: 'SvelteReactivity.Values.abort_owned' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.abort_owned

/-- info: 'SvelteReactivity.Values.teardowns_handled' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.teardowns_handled

/-- info: 'SvelteReactivity.Values.teardowns_unhandled' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.teardowns_unhandled

/-- info: 'SvelteReactivity.Values.server_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.server_unique

/-- info: 'SvelteReactivity.Values.hydrated_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.Values.hydrated_id

/-- info: 'SvelteReactivity.Values.clientIds_client_ge' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.clientIds_client_ge

/-- info: 'SvelteReactivity.Values.server_mem_clientIds' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.server_mem_clientIds

/-- info: 'SvelteReactivity.Values.clientIds_nodup_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.clientIds_nodup_iff

/-- info: 'SvelteReactivity.Values.hydKeys_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.hydKeys_eq

/-- info: 'SvelteReactivity.Values.client_distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.client_distinct

/-- info: 'SvelteReactivity.Values.client_distinct_one_render' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.client_distinct_one_render

/-- info: 'SvelteReactivity.Values.two_renders_collide' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.two_renders_collide

/-- info: 'SvelteReactivity.Values.host_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.host_spec

/-- info: 'SvelteReactivity.Values.inspect_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.inspect_calls

/-- info: 'SvelteReactivity.Values.eager_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.eager_value

/-- info: 'SvelteReactivity.Values.server_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.server_spec

/-- info: 'SvelteReactivity.Values.Flush.lex3' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.Values.Flush.lex3

/-- info: 'SvelteReactivity.Values.Flush.step_dec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Flush.step_dec

/-- info: 'SvelteReactivity.Values.Flush.step_count_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Flush.step_count_le

/-- info: 'SvelteReactivity.Values.Flush.step_count_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Flush.step_count_mono

/-- info: 'SvelteReactivity.Values.Flush.steps_count_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Flush.steps_count_le

/-- info: 'SvelteReactivity.Values.Flush.reset_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Flush.reset_cycle

/-- info: 'SvelteReactivity.Values.Flush.steps_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Flush.steps_add

/-- info: 'SvelteReactivity.Values.Flush.reset_never_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Flush.reset_never_ends

/-- info: 'SvelteReactivity.Values.Flush.shared_exceeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Flush.shared_exceeds

/-- info: 'SvelteReactivity.Values.Tree.destroy_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.destroy_sub

/-- info: 'SvelteReactivity.Values.Tree.destroyL_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.destroyL_sub

/-- info: 'SvelteReactivity.Values.Tree.evIds_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.evIds_append

/-- info: 'SvelteReactivity.Values.Tree.destroy_teardowns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.destroy_teardowns

/-- info: 'SvelteReactivity.Values.Tree.destroy_teardowns.destroyL_teardowns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.destroy_teardowns.destroyL_teardowns

/-- info: 'SvelteReactivity.Values.Tree.destroy_once' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.destroy_once

/-- info: 'SvelteReactivity.Values.Tree.rerun_events' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.rerun_events

/-- info: 'SvelteReactivity.Values.Tree.rerun_ids' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.rerun_ids

/-- info: 'SvelteReactivity.Values.Tree.rerun_old_gone' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.rerun_old_gone

/-- info: 'SvelteReactivity.Values.Tree.rerunAt_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.rerunAt_other

/-- info: 'SvelteReactivity.Values.Tree.destroyed_not_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.destroyed_not_run

/-- info: 'SvelteReactivity.Values.Tree.rerun_destroyed_not_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.rerun_destroyed_not_run

/-- info: 'SvelteReactivity.Values.Tree.destroy_infix_L' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.destroy_infix_L

/-- info: 'SvelteReactivity.Values.Tree.destroy_infix' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.destroy_infix

/-- info: 'SvelteReactivity.Values.Tree.destroy_children_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.Values.Tree.destroy_children_first

/-- info: 'SvelteReactivity.Values.truncate_ownKeys_notified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.truncate_ownKeys_notified

/-- info: 'SvelteReactivity.Values.truncate_absent_no_bump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.truncate_absent_no_bump

/-- info: 'SvelteReactivity.Values.pop_bumps_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.Values.pop_bumps_version
