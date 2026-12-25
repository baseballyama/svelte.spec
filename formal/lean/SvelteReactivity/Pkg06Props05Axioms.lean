/-
  Annex D.1, package 06-props-05: the axioms on which the theorems of `Pkg06Props05*.lean` depend. The build fails if a
  theorem comes to depend on another axiom.
-/
import SvelteReactivity.Pkg06Props05Examples

/-- info: 'SvelteReactivity.Pkg06Props05.Keep.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.Keep.refl

/-- info: 'SvelteReactivity.Pkg06Props05.Keep.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.Keep.trans

/-- info: 'SvelteReactivity.Pkg06Props05.Keep.of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.Keep.of

/-- info: 'SvelteReactivity.Pkg06Props05.keep_rd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.keep_rd

/-- info: 'SvelteReactivity.Pkg06Props05.keep_asn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.keep_asn

/-- info: 'SvelteReactivity.Pkg06Props05.proxify_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.proxify_keep

/-- info: 'SvelteReactivity.Pkg06Props05.setS_req' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.setS_req

/-- info: 'SvelteReactivity.Pkg06Props05.writeSrc_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.writeSrc_keep

/-- info: 'SvelteReactivity.Pkg06Props05.readSig_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.readSig_keep

/-- info: 'SvelteReactivity.Pkg06Props05.assignD_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.assignD_keep

/-- info: 'SvelteReactivity.Pkg06Props05.step_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.step_keep

/-- info: 'SvelteReactivity.Pkg06Props05.exec_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.exec_keep

/-- info: 'SvelteReactivity.Pkg06Props05.checkDeps_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.checkDeps_keep

/-- info: 'SvelteReactivity.Pkg06Props05.upd_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.upd_keep

/-- info: 'SvelteReactivity.Pkg06Props05.prog_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.prog_keep

/-- info: 'SvelteReactivity.Pkg06Props05.visit_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.visit_keep

/-- info: 'SvelteReactivity.Pkg06Props05.visits_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.visits_keep

/-- info: 'SvelteReactivity.Pkg06Props05.flush_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.flush_keep

/-- info: 'SvelteReactivity.Pkg06Props05.init_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.init_keep

/-- info: 'SvelteReactivity.Pkg06Props05.hop_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.hop_src

/-- info: 'SvelteReactivity.Pkg06Props05.hist_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.hist_src

/-- info: 'SvelteReactivity.Pkg06Props05.start_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.start_src

/-- info: 'SvelteReactivity.Pkg06Props05.reach_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.reach_src

/-- info: 'SvelteReactivity.Pkg06Props05.note_rq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.note_rq

/-- info: 'SvelteReactivity.Pkg06Props05.pure_rq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.pure_rq

/-- info: 'SvelteReactivity.Pkg06Props05.local_noSignal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.local_noSignal

/-- info: 'SvelteReactivity.Pkg06Props05.treads_andThen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.treads_andThen

/-- info: 'SvelteReactivity.Pkg06Props05.local_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.local_reads

/-- info: 'SvelteReactivity.Pkg06Props05.getter_dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.getter_dep

/-- info: 'SvelteReactivity.Pkg06Props05.dep_getter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.dep_getter

/-- info: 'SvelteReactivity.Pkg06Props05.exec_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.exec_stored

/-- info: 'SvelteReactivity.Pkg06Props05.storedSt_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.storedSt_quiet

/-- info: 'SvelteReactivity.Pkg06Props05.write_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.write_local

/-- info: 'SvelteReactivity.Pkg06Props05.ParentKept.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.ParentKept.trans

/-- info: 'SvelteReactivity.Pkg06Props05.storedSt_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.storedSt_kept

/-- info: 'SvelteReactivity.Pkg06Props05.assignSt_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.assignSt_kept

/-- info: 'SvelteReactivity.Pkg06Props05.local_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.local_write

/-- info: 'SvelteReactivity.Pkg06Props05.read_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.read_fresh

/-- info: 'SvelteReactivity.Pkg06Props05.written_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.written_value

/-- info: 'SvelteReactivity.Pkg06Props05.pure_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.pure_mode

/-- info: 'SvelteReactivity.Pkg06Props05.pure_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.pure_rep

/-- info: 'SvelteReactivity.Pkg06Props05.get_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.get_again

/-- info: 'SvelteReactivity.Pkg06Props05.visit_runs_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.visit_runs_sig

/-- info: 'SvelteReactivity.Pkg06Props05.visits_run_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.visits_run_sig

/-- info: 'SvelteReactivity.Pkg06Props05.sig_change_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.sig_change_runs

/-- info: 'SvelteReactivity.Pkg06Props05.after_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.after_ok

/-- info: 'SvelteReactivity.Pkg06Props05.init_setter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.init_setter

/-- info: 'SvelteReactivity.Pkg06Props05.init_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.init_unbound

/-- info: 'SvelteReactivity.Pkg06Props05.IsLocal.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.IsLocal.later

/-- info: 'SvelteReactivity.Pkg06Props05.IsLocal.readable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.IsLocal.readable

/-- info: 'SvelteReactivity.Pkg06Props05.below_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.below_of

/-- info: 'SvelteReactivity.Pkg06Props05.local_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.local_assign

/-- info: 'SvelteReactivity.Pkg06Props05.local_readers_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.local_readers_run

/-- info: 'SvelteReactivity.Pkg06Props05.not_proxied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.not_proxied

/-- info: 'SvelteReactivity.Pkg06Props05.not_proxied_mutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.not_proxied_mutation

/-- info: 'SvelteReactivity.Pkg06Props05.assigned_proxied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.assigned_proxied

/-- info: 'SvelteReactivity.Pkg06Props05.assigned_mutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.assigned_mutation

/-- info: 'SvelteReactivity.Pkg06Props05.deep_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.deep_later

/-- info: 'SvelteReactivity.Pkg06Props05.deep_later_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.deep_later_fields

/-- info: 'SvelteReactivity.Pkg06Props05.assigned_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.assigned_deep

/-- info: 'SvelteReactivity.Pkg06Props05.discarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.discarded

/-- info: 'SvelteReactivity.Pkg06Props05.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.kept

/-- info: 'SvelteReactivity.Pkg06Props05.setOp_asn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.setOp_asn

/-- info: 'SvelteReactivity.Pkg06Props05.parent_write_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.parent_write_wins

/-- info: 'SvelteReactivity.Pkg06Props05.parent_variable_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.parent_variable_wins

/-- info: 'SvelteReactivity.Pkg06Props05.same_write_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.same_write_kept

/-- info: 'SvelteReactivity.Pkg06Props05.set_accessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.set_accessor

/-- info: 'SvelteReactivity.Pkg06Props05.write_setter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.write_setter

/-- info: 'SvelteReactivity.Pkg06Props05.bound_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.bound_write

/-- info: 'SvelteReactivity.Pkg06Props05.bound_write_readers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.bound_write_readers

/-- info: 'SvelteReactivity.Pkg06Props05.ite_both' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.ite_both

/-- info: 'SvelteReactivity.Pkg06Props05.set_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.set_run

/-- info: 'SvelteReactivity.Pkg06Props05.member_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.member_set

/-- info: 'SvelteReactivity.Pkg06Props05.bound_variable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.bound_variable

/-- info: 'SvelteReactivity.Pkg06Props05.chain_inherited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.chain_inherited

/-- info: 'SvelteReactivity.Pkg06Props05.read_inherited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.read_inherited

/-- info: 'SvelteReactivity.Pkg06Props05.jsObj_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.jsObj_props

/-- info: 'SvelteReactivity.Pkg06Props05.jsObj_begins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.jsObj_begins

/-- info: 'SvelteReactivity.Pkg06Props05.own_setter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.own_setter

/-- info: 'SvelteReactivity.Pkg06Props05.inherited_setter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.inherited_setter

/-- info: 'SvelteReactivity.Pkg06Props05.proxy_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.proxy_write

/-- info: 'SvelteReactivity.Pkg06Props05.proxy_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.proxy_absent

/-- info: 'SvelteReactivity.Pkg06Props05.not_bindable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.not_bindable

/-- info: 'SvelteReactivity.Pkg06Props05.unbound_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.unbound_round

/-- info: 'SvelteReactivity.Pkg06Props05.bind_is_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.bind_is_written

/-- info: 'SvelteReactivity.Pkg06Props05.element_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.element_binding

/-- info: 'SvelteReactivity.Pkg06Props05.andThen_assoc' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.andThen_assoc

/-- info: 'SvelteReactivity.Pkg06Props05.forHead_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.forHead_append

/-- info: 'SvelteReactivity.Pkg06Props05.for_head_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.for_head_each

/-- info: 'SvelteReactivity.Pkg06Props05.for_head_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.for_head_local

/-- info: 'SvelteReactivity.Pkg06Props05.for_head_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.for_head_last

/-- info: 'SvelteReactivity.Pkg06Props05.update_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.update_prop

/-- info: 'SvelteReactivity.Pkg06Props05.updated_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.updated_value

/-- info: 'SvelteReactivity.Pkg06Props05.assign_converted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.assign_converted

/-- info: 'SvelteReactivity.Pkg06Props05.assigned_object_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.assigned_object_deep

/-- info: 'SvelteReactivity.Pkg06Props05.layers_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.layers_skip

/-- info: 'SvelteReactivity.Pkg06Props05.bound_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg06Props05.bound_layer
