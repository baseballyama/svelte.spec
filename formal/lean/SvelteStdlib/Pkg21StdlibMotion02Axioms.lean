/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-02: the axioms of every theorem of
  Pkg21StdlibMotion02*.lean (sec-annex-d-core-axioms). Only the standard axioms propext,
  Classical.choice and Quot.sound may appear.
-/

import SvelteStdlib.Pkg21StdlibMotion02Examples
import SvelteStdlib.Pkg21StdlibMotion02Observed

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.lookup_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.lookup_none

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.typeof_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.typeof_other

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.depth_suffices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.depth_suffices

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.easing_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.easing_exports

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.transition_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.transition_exports

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.animate_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.animate_exports

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.events_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.events_exports

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.attachments_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.attachments_exports

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.motion_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.motion_exports

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.value_shape' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.value_shape

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.ExtI.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.ExtI.refl

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.ExtI.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.ExtI.trans

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.ExtI.val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.ExtI.val

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.ExtI.good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.ExtI.good

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.ExtI.noList' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.ExtI.noList

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.fit_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.fit_mono

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.ExtI.fit' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.ExtI.fit

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.ExtI.staleDeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.ExtI.staleDeps

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Ext.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Ext.trans

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Ext.ofI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Ext.ofI

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Ext.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Ext.refl

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Ext.congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Ext.congr

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.inst_step_shape' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.inst_step_shape

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.inst_step_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.inst_step_props

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.subStep_extI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.subStep_extI

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.subStep_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.subStep_ext

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.foldl_rel' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.foldl_rel

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Same.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Same.refl

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Same.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Same.trans

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.subStep_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.subStep_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.tearAll_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.tearAll_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.tearIf_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.tearIf_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.subAll_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.subAll_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.tearAll_ders' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.tearAll_ders

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.subAll_ders' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.subAll_ders

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.runTasks_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.runTasks_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.dispatch_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.dispatch_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.goodReads_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.goodReads_append

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.fit_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.fit_other

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.AccOk.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.AccOk.mono

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.readCur_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.readCur_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.dep_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.dep_mem

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.exec_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.exec_ok

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.accOk_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.accOk_start

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.setDer_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.setDer_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.refresh_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.refresh_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.refresh_evals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.refresh_evals

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.connect_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.connect_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.readDer_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.readDer_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.readDer_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.readDer_some

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.disconnect_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.disconnect_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.disconnectAll_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.disconnectAll_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.checkDeps_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.checkDeps_same

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Same.fext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Same.fext

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.FExt.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.FExt.refl

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.FExt.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.FExt.trans

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.runEff_fext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.runEff_fext

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.visit_fext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.visit_fext

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.checkDeps_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.checkDeps_stale

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.checkDeps_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.checkDeps_der

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.visit_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.visit_stale

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.visit_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.visit_der

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.visits_fext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.visits_fext

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.visits_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.visits_stale

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.visits_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.visits_der

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.FExt.congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.FExt.congr

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.flush_fext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.flush_fext

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.flush_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.flush_runs

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.flush_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.flush_stale

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.flush_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.flush_der

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.FExt.fwd' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.FExt.fwd

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Fwd.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Fwd.refl

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Fwd.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Fwd.trans

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Fwd.ofInsts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Fwd.ofInsts

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.append_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.append_get

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.append_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.append_cases

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Fwd.new' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Fwd.new

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.construct_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.construct_fwd

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.host_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.host_get

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.host_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.host_fwd

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.effect_fwd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.effect_fwd

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.derived_fwd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.derived_fwd

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.destroy_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.destroy_fwd

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Fwd.congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Fwd.congr

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.step_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.step_fwd

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.after_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.after_nil

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.after_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.after_cons

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.after_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.after_append

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.after_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.after_fwd

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.fixed_shape' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.fixed_shape

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.step_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.step_obj

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.after_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.after_obj

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.normalize_reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.normalize_reduce

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.init_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.init_client

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.init_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.init_server

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.reduced_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.reduced_lookup

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.reduced_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.reduced_object

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.reduced_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.reduced_instance

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.reduced_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.reduced_current

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.reach_inv

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.change_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.change_stale

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.change_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.change_reruns

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.reduced_reactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.reduced_reactive

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.reduced_reactive_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.reduced_reactive_now

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.reduced_reactive_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.reduced_reactive_derived

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.reduced_reactive_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.reduced_reactive_through

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.reduced_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.reduced_server

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.lastRun_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.lastRun_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.lastRun_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.lastRun_eval

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.lastEval_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.lastEval_eval

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.lastEval_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.lastEval_run

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Keep.of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Keep.of

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Keep.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Keep.refl

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Keep.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Keep.trans

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.foldl_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.foldl_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.subStep_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.subStep_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.tearAll_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.tearAll_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.tearIf_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.tearIf_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.runTasks_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.runTasks_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.dispatch_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.dispatch_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.setDer_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.setDer_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.readCur_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.readCur_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.exec_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.exec_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.refresh_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.refresh_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.connect_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.connect_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.readDer_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.readDer_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.disconnect_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.disconnect_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.disconnectAll_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.disconnectAll_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.checkDeps_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.checkDeps_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Keep.obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Keep.obs

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.Obs.congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.Obs.congr

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.runEff_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.runEff_get

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.visit_obs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.visit_obs

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.visits_obs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.visits_obs

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.flush_obs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.flush_obs

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.elim_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.elim_append

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.construct_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.construct_keep

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.step_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.step_obs

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.after_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.after_obs

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.obs_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.obs_reach

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.step_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.step_live

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.after_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.after_live

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.reach_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.reach_live

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.reduced_reactive_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.reduced_reactive_observed

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.reduced_reactive_derived_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.reduced_reactive_derived_observed

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.exec_reads' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.exec_reads

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.visit_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.visit_other

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.visits_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.visits_other

/-- info: 'SvelteStdlib.Pkg21StdlibMotion02.effect_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg21StdlibMotion02.effect_reads
