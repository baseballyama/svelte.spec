/-
  Annex D.12 (SvelteElements), package "19-custom-elements-07": axiom audit of the files
  `SvelteElements/Pkg19CustomElements07*.lean`. Each `#guard_msgs` fails the build if a theorem
  depends on anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg19CustomElements07Examples

/-- info: 'SvelteElements.Pkg19CustomElements07.runP_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.runP_eq

/-- info: 'SvelteElements.Pkg19CustomElements07.mem_addDep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.mem_addDep

/-- info: 'SvelteElements.Pkg19CustomElements07.reads_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.reads_mono

/-- info: 'SvelteElements.Pkg19CustomElements07.prog_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.prog_congr

/-- info: 'SvelteElements.Pkg19CustomElements07.evs_within' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.evs_within

/-- info: 'SvelteElements.Pkg19CustomElements07.setterKeys_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.setterKeys_data

/-- info: 'SvelteElements.Pkg19CustomElements07.slot_own' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.slot_own

/-- info: 'SvelteElements.Pkg19CustomElements07.setterNames_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.setterNames_data

/-- info: 'SvelteElements.Pkg19CustomElements07.upd_upd' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.upd_upd

/-- info: 'SvelteElements.Pkg19CustomElements07.upd_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.upd_same

/-- info: 'SvelteElements.Pkg19CustomElements07.assign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.assign_spec

/-- info: 'SvelteElements.Pkg19CustomElements07.setData_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.setData_spec

/-- info: 'SvelteElements.Pkg19CustomElements07.calls_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.calls_append

/-- info: 'SvelteElements.Pkg19CustomElements07.assigned_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.assigned_append

/-- info: 'SvelteElements.Pkg19CustomElements07.Event.within.quiet' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Event.within.quiet

/-- info: 'SvelteElements.Pkg19CustomElements07.calls_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.calls_quiet

/-- info: 'SvelteElements.Pkg19CustomElements07.assigned_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.assigned_quiet

/-- info: 'SvelteElements.Pkg19CustomElements07.evs_quiet' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.evs_quiet

/-- info: 'SvelteElements.Pkg19CustomElements07.attrAfter_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.attrAfter_snoc

/-- info: 'SvelteElements.Pkg19CustomElements07.Same.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Same.refl

/-- info: 'SvelteElements.Pkg19CustomElements07.Same.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Same.trans

/-- info: 'SvelteElements.Pkg19CustomElements07.Same.get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Same.get

/-- info: 'SvelteElements.Pkg19CustomElements07.Same.named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Same.named

/-- info: 'SvelteElements.Pkg19CustomElements07.Event.ok.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Event.ok.mono

/-- info: 'SvelteElements.Pkg19CustomElements07.Event.within.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Event.within.ok

/-- info: 'SvelteElements.Pkg19CustomElements07.Core.log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Core.log

/-- info: 'SvelteElements.Pkg19CustomElements07.Same.callOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Same.callOf

/-- info: 'SvelteElements.Pkg19CustomElements07.core_setData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.core_setData

/-- info: 'SvelteElements.Pkg19CustomElements07.evs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.evs_ok

/-- info: 'SvelteElements.Pkg19CustomElements07.Frame.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Frame.refl

/-- info: 'SvelteElements.Pkg19CustomElements07.Frame.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Frame.trans

/-- info: 'SvelteElements.Pkg19CustomElements07.runE_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.runE_spec

/-- info: 'SvelteElements.Pkg19CustomElements07.runAll_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.runAll_spec

/-- info: 'SvelteElements.Pkg19CustomElements07.EffOK.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.EffOK.current

/-- info: 'SvelteElements.Pkg19CustomElements07.nodup_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.nodup_unique

/-- info: 'SvelteElements.Pkg19CustomElements07.flatMap_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.flatMap_single

/-- info: 'SvelteElements.Pkg19CustomElements07.nodup_of_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.nodup_of_map

/-- info: 'SvelteElements.Pkg19CustomElements07.newCalls_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.newCalls_of

/-- info: 'SvelteElements.Pkg19CustomElements07.callOf_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.callOf_named

/-- info: 'SvelteElements.Pkg19CustomElements07.effOK_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.effOK_after

/-- info: 'SvelteElements.Pkg19CustomElements07.flush_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.flush_inv

/-- info: 'SvelteElements.Pkg19CustomElements07.set_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.set_inv

/-- info: 'SvelteElements.Pkg19CustomElements07.upgrade_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.upgrade_keeps

/-- info: 'SvelteElements.Pkg19CustomElements07.define_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.define_inv

/-- info: 'SvelteElements.Pkg19CustomElements07.ev_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.ev_inv

/-- info: 'SvelteElements.Pkg19CustomElements07.event_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.event_name

/-- info: 'SvelteElements.Pkg19CustomElements07.data_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.data_name

/-- info: 'SvelteElements.Pkg19CustomElements07.names_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.names_nodup

/-- info: 'SvelteElements.Pkg19CustomElements07.decl_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.decl_events

/-- info: 'SvelteElements.Pkg19CustomElements07.decl_merges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.decl_merges

/-- info: 'SvelteElements.Pkg19CustomElements07.element_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.element_els

/-- info: 'SvelteElements.Pkg19CustomElements07.fresh_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.fresh_none

/-- info: 'SvelteElements.Pkg19CustomElements07.calls_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.calls_none

/-- info: 'SvelteElements.Pkg19CustomElements07.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.new_spec

/-- info: 'SvelteElements.Pkg19CustomElements07.created_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.created_core

/-- info: 'SvelteElements.Pkg19CustomElements07.mount_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.mount_inv

/-- info: 'SvelteElements.Pkg19CustomElements07.inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.inv_reach

/-- info: 'SvelteElements.Pkg19CustomElements07.Reach.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Reach.step

/-- info: 'SvelteElements.Pkg19CustomElements07.not_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.not_is

/-- info: 'SvelteElements.Pkg19CustomElements07.named_of_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.named_of_call

/-- info: 'SvelteElements.Pkg19CustomElements07.applied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.applied

/-- info: 'SvelteElements.Pkg19CustomElements07.mem_setterNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.mem_setterNames

/-- info: 'SvelteElements.Pkg19CustomElements07.define_registers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.define_registers

/-- info: 'SvelteElements.Pkg19CustomElements07.defined_setter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.defined_setter

/-- info: 'SvelteElements.Pkg19CustomElements07.setter_receives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.setter_receives

/-- info: 'SvelteElements.Pkg19CustomElements07.last_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.last_attr

/-- info: 'SvelteElements.Pkg19CustomElements07.defined_no_setter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.defined_no_setter

/-- info: 'SvelteElements.Pkg19CustomElements07.undefined_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.undefined_object

/-- info: 'SvelteElements.Pkg19CustomElements07.undefined_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.undefined_primitive

/-- info: 'SvelteElements.Pkg19CustomElements07.text_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.text_values

/-- info: 'SvelteElements.Pkg19CustomElements07.object_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.object_own

/-- info: 'SvelteElements.Pkg19CustomElements07.written_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.written_names

/-- info: 'SvelteElements.Pkg19CustomElements07.flush_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.flush_calls

/-- info: 'SvelteElements.Pkg19CustomElements07.flush_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.flush_current

/-- info: 'SvelteElements.Pkg19CustomElements07.only_runs_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.only_runs_call

/-- info: 'SvelteElements.Pkg19CustomElements07.mount_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.mount_calls

/-- info: 'SvelteElements.Pkg19CustomElements07.is_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.is_calls

/-- info: 'SvelteElements.Pkg19CustomElements07.is_as_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.is_as_name

/-- info: 'SvelteElements.Pkg19CustomElements07.ordinary_not_applied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.ordinary_not_applied

/-- info: 'SvelteElements.Pkg19CustomElements07.setter_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.setter_untracked

/-- info: 'SvelteElements.Pkg19CustomElements07.deps_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.deps_exact

/-- info: 'SvelteElements.Pkg19CustomElements07.setter_reads_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.setter_reads_ignored

/-- info: 'SvelteElements.Pkg19CustomElements07.event_not_applied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.event_not_applied

/-- info: 'SvelteElements.Pkg19CustomElements07.event_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.event_handled

/-- info: 'SvelteElements.Pkg19CustomElements07.Spread.step6_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Spread.step6_key

/-- info: 'SvelteElements.Pkg19CustomElements07.Spread.step6_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Spread.step6_only

/-- info: 'SvelteElements.Pkg19CustomElements07.Spread.performAll_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Spread.performAll_other

/-- info: 'SvelteElements.Pkg19CustomElements07.Spread.fold_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Spread.fold_key

/-- info: 'SvelteElements.Pkg19CustomElements07.Spread.spread_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Spread.spread_key

/-- info: 'SvelteElements.Pkg19CustomElements07.Spread.spread_setter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Spread.spread_setter

/-- info: 'SvelteElements.Pkg19CustomElements07.Spread.spread_no_setter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Spread.spread_no_setter

/-- info: 'SvelteElements.Pkg19CustomElements07.Spread.spread_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Spread.spread_apply

/-- info: 'SvelteElements.Pkg19CustomElements07.Examples.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Examples.reach

/-- info: 'SvelteElements.Pkg19CustomElements07.Examples.of_any' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Examples.of_any

/-- info: 'SvelteElements.Pkg19CustomElements07.Examples.t_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Examples.t_data

/-- info: 'SvelteElements.Pkg19CustomElements07.Examples.b_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Examples.b_data

/-- info: 'SvelteElements.Pkg19CustomElements07.Examples.reach1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.Examples.reach1

/-- info: 'SvelteElements.Pkg19CustomElements07.received_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.received_append

/-- info: 'SvelteElements.Pkg19CustomElements07.received_evs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.received_evs

/-- info: 'SvelteElements.Pkg19CustomElements07.slot_look' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.slot_look

/-- info: 'SvelteElements.Pkg19CustomElements07.act_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.act_prop

/-- info: 'SvelteElements.Pkg19CustomElements07.slot_last' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.slot_last

/-- info: 'SvelteElements.Pkg19CustomElements07.look_setData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.look_setData

/-- info: 'SvelteElements.Pkg19CustomElements07.look_runE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.look_runE

/-- info: 'SvelteElements.Pkg19CustomElements07.look_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.look_others

/-- info: 'SvelteElements.Pkg19CustomElements07.look_runAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.look_runAll

/-- info: 'SvelteElements.Pkg19CustomElements07.lands_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.lands_of

/-- info: 'SvelteElements.Pkg19CustomElements07.flush_lands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.flush_lands

/-- info: 'SvelteElements.Pkg19CustomElements07.mount_lands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.mount_lands

/-- info: 'SvelteElements.Pkg19CustomElements07.static_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.static_text

/-- info: 'SvelteElements.Pkg19CustomElements07.lower_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.lower_is

/-- info: 'SvelteElements.Pkg19CustomElements07.dyn_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.dyn_call

/-- info: 'SvelteElements.Pkg19CustomElements07.dyn_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.dyn_inv

/-- info: 'SvelteElements.Pkg19CustomElements07.dyn_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements07.dyn_is

/-- info: 'SvelteElements.Pkg19CustomElements07.Spread.spread_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg19CustomElements07.Spread.spread_default
