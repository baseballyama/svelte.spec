/-
  Annex D.6 (SvelteRender), work package 11-bindings-10: the axioms of every theorem of Pkg11Bindings10*.lean (sec-annex-d-core-axioms).
  Only the standard axioms propext, Classical.choice and Quot.sound may appear.
-/
import SvelteRender.Pkg11Bindings10Examples

/-- info: 'SvelteRender.Pkg11Bindings10.Fwd.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.Fwd.refl

/-- info: 'SvelteRender.Pkg11Bindings10.Fwd.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.Fwd.trans

/-- info: 'SvelteRender.Pkg11Bindings10.Adv.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.Adv.refl

/-- info: 'SvelteRender.Pkg11Bindings10.Adv.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.Adv.trans

/-- info: 'SvelteRender.Pkg11Bindings10.Adv.ofSt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.Adv.ofSt

/-- info: 'SvelteRender.Pkg11Bindings10.after_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.after_adv

/-- info: 'SvelteRender.Pkg11Bindings10.flush_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.flush_adv

/-- info: 'SvelteRender.Pkg11Bindings10.renew_adv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.renew_adv

/-- info: 'SvelteRender.Pkg11Bindings10.newObj_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.newObj_ok

/-- info: 'SvelteRender.Pkg11Bindings10.IOK.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.IOK.trans

/-- info: 'SvelteRender.Pkg11Bindings10.exec_iok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.exec_iok

/-- info: 'SvelteRender.Pkg11Bindings10.makeD_iok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.makeD_iok

/-- info: 'SvelteRender.Pkg11Bindings10.boundL_iok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.boundL_iok

/-- info: 'SvelteRender.Pkg11Bindings10.boundOf_iok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.boundOf_iok

/-- info: 'SvelteRender.Pkg11Bindings10.makeLocal_iok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.makeLocal_iok

/-- info: 'SvelteRender.Pkg11Bindings10.initProp_iok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.initProp_iok

/-- info: 'SvelteRender.Pkg11Bindings10.initAll_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.initAll_ok

/-- info: 'SvelteRender.Pkg11Bindings10.lastDef_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.lastDef_snoc

/-- info: 'SvelteRender.Pkg11Bindings10.addDef_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.addDef_last

/-- info: 'SvelteRender.Pkg11Bindings10.addBind_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.addBind_last

/-- info: 'SvelteRender.Pkg11Bindings10.bound_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.bound_layer

/-- info: 'SvelteRender.Pkg11Bindings10.initAll_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.initAll_made

/-- info: 'SvelteRender.Pkg11Bindings10.PAdv.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.PAdv.refl

/-- info: 'SvelteRender.Pkg11Bindings10.PAdv.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.PAdv.trans

/-- info: 'SvelteRender.Pkg11Bindings10.PAdv.ofW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.PAdv.ofW

/-- info: 'SvelteRender.Pkg11Bindings10.graph_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.graph_N

/-- info: 'SvelteRender.Pkg11Bindings10.outside_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.outside_adv

/-- info: 'SvelteRender.Pkg11Bindings10.newInit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.newInit_ok

/-- info: 'SvelteRender.Pkg11Bindings10.mounted_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.mounted_adv

/-- info: 'SvelteRender.Pkg11Bindings10.mounted_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.mounted_self

/-- info: 'SvelteRender.Pkg11Bindings10.mountInst_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.mountInst_adv

/-- info: 'SvelteRender.Pkg11Bindings10.leave_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.leave_adv

/-- info: 'SvelteRender.Pkg11Bindings10.create_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.create_adv

/-- info: 'SvelteRender.Pkg11Bindings10.which_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.which_adv

/-- info: 'SvelteRender.Pkg11Bindings10.switch_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.switch_adv

/-- info: 'SvelteRender.Pkg11Bindings10.showComp_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.showComp_adv

/-- info: 'SvelteRender.Pkg11Bindings10.round_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.round_adv

/-- info: 'SvelteRender.Pkg11Bindings10.flushP_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.flushP_adv

/-- info: 'SvelteRender.Pkg11Bindings10.step_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.step_adv

/-- info: 'SvelteRender.Pkg11Bindings10.steps_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.steps_adv

/-- info: 'SvelteRender.Pkg11Bindings10.blank_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.blank_ok

/-- info: 'SvelteRender.Pkg11Bindings10.start_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.start_adv

/-- info: 'SvelteRender.Pkg11Bindings10.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.run_ok

/-- info: 'SvelteRender.Pkg11Bindings10.element_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.element_plain

/-- info: 'SvelteRender.Pkg11Bindings10.precedence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.precedence

/-- info: 'SvelteRender.Pkg11Bindings10.bound_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.bound_prop

/-- info: 'SvelteRender.Pkg11Bindings10.component_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.component_get

/-- info: 'SvelteRender.Pkg11Bindings10.component_get_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.component_get_reruns

/-- info: 'SvelteRender.Pkg11Bindings10.component_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.component_set

/-- info: 'SvelteRender.Pkg11Bindings10.component_set_variable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.component_set_variable

/-- info: 'SvelteRender.Pkg11Bindings10.outside_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.outside_eff

/-- info: 'SvelteRender.Pkg11Bindings10.leave_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.leave_eff

/-- info: 'SvelteRender.Pkg11Bindings10.showComp_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.showComp_eff

/-- info: 'SvelteRender.Pkg11Bindings10.eruns_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.eruns_mono

/-- info: 'SvelteRender.Pkg11Bindings10.flushP_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.flushP_mono

/-- info: 'SvelteRender.Pkg11Bindings10.readers_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.readers_round

/-- info: 'SvelteRender.Pkg11Bindings10.readers_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.readers_run

/-- info: 'SvelteRender.Pkg11Bindings10.component_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.component_function

/-- info: 'SvelteRender.Pkg11Bindings10.flush_upToDate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.flush_upToDate

/-- info: 'SvelteRender.Pkg11Bindings10.same_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.same_place

/-- info: 'SvelteRender.Pkg11Bindings10.current_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.current_instance

/-- info: 'SvelteRender.Pkg11Bindings10.jsEq_obj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.jsEq_obj

/-- info: 'SvelteRender.Pkg11Bindings10.bind_this_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.bind_this_new

/-- info: 'SvelteRender.Pkg11Bindings10.lookup_putProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.lookup_putProp

/-- info: 'SvelteRender.Pkg11Bindings10.lookup_putProp_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.lookup_putProp_ne

/-- info: 'SvelteRender.Pkg11Bindings10.elProp_setEl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.elProp_setEl

/-- info: 'SvelteRender.Pkg11Bindings10.event_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.event_sets

/-- info: 'SvelteRender.Pkg11Bindings10.effect_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.effect_writes

/-- info: 'SvelteRender.Pkg11Bindings10.readonly_no_getter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.readonly_no_getter

/-- info: 'SvelteRender.Pkg11Bindings10.member_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.member_place

/-- info: 'SvelteRender.Pkg11Bindings10.proxify_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.proxify_run

/-- info: 'SvelteRender.Pkg11Bindings10.setProp_assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.setProp_assigned

/-- info: 'SvelteRender.Pkg11Bindings10.now_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.now_get

/-- info: 'SvelteRender.Pkg11Bindings10.member_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.member_event

/-- info: 'SvelteRender.Pkg11Bindings10.set_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.set_derived

/-- info: 'SvelteRender.Pkg11Bindings10.derived_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.derived_place

/-- info: 'SvelteRender.Pkg11Bindings10.made_derived' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.made_derived

/-- info: 'SvelteRender.Pkg11Bindings10.event_overrides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.event_overrides

/-- info: 'SvelteRender.Pkg11Bindings10.child_overrides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.child_overrides

/-- info: 'SvelteRender.Pkg11Bindings10.Examples.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.Examples.inv

/-- info: 'SvelteRender.Pkg11Bindings10.Examples.inv2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.Examples.inv2

/-- info: 'SvelteRender.Pkg11Bindings10.Examples.ok_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.Examples.ok_of

/-- info: 'SvelteRender.Pkg11Bindings10.Examples.comp_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.Examples.comp_of

/-- info: 'SvelteRender.Pkg11Bindings10.Examples.plain_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.Examples.plain_of

/-- info: 'SvelteRender.Pkg11Bindings10.Examples.binds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.Examples.binds

/-- info: 'SvelteRender.Pkg11Bindings10.Examples.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.Examples.bound

/-- info: 'SvelteRender.Pkg11Bindings10.Examples.bound2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.Examples.bound2

/-- info: 'SvelteRender.Pkg11Bindings10.BoundProp.passed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.BoundProp.passed

/-- info: 'SvelteRender.Pkg11Bindings10.passed_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.passed_prop

/-- info: 'SvelteRender.Pkg11Bindings10.read_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.read_place

/-- info: 'SvelteRender.Pkg11Bindings10.component_get_unassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.component_get_unassigned

/-- info: 'SvelteRender.Pkg11Bindings10.proxify_heap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg11Bindings10.proxify_heap
