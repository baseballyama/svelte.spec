/-
  Annex D.12 (SvelteElements), area "r1920b-opts": the axiom audit of the theorems of
  SvelteElements/R1920BOptsInv.lean, R1920BOptsComp.lean, R1920BOptsDom.lean, R1920BOptsSim.lean,
  R1920BOptsAction.lean, R1920BOptsLive.lean and R1920BOptsActionLive.lean
  (sec-annex-d-elements-r1920b-opts). Each theorem depends only on the
  standard axioms (propext, Classical.choice, Quot.sound) or on none, and on no axiom of the
  project.
-/

import SvelteElements.R1920BOptsSim
import SvelteElements.R1920BOptsAction
import SvelteElements.R1920BOptsLive
import SvelteElements.R1920BOptsActionLive

/-- info: 'SvelteElements.CE.R1920BOpts.bind_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.bind_ok

/-- info: 'SvelteElements.CE.R1920BOpts.xstep_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.xstep_add_eq

/-- info: 'SvelteElements.CE.R1920BOpts.xstep_rem_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.xstep_rem_eq

/-- info: 'SvelteElements.CE.R1920BOpts.hadd_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hadd_ok

/-- info: 'SvelteElements.CE.R1920BOpts.hrem_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hrem_ok

/-- info: 'SvelteElements.CE.R1920BOpts.Inv.new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.Inv.new

/-- info: 'SvelteElements.CE.R1920BOpts.map_key_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.map_key_filter

/-- info: 'SvelteElements.CE.R1920BOpts.nodup_map_filter' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nodup_map_filter

/-- info: 'SvelteElements.CE.R1920BOpts.sigAborted_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.sigAborted_mono

/-- info: 'SvelteElements.CE.R1920BOpts.hadd_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hadd_inv

/-- info: 'SvelteElements.CE.R1920BOpts.hrem_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hrem_inv

/-- info: 'SvelteElements.CE.R1920BOpts.dropE_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.dropE_inv

/-- info: 'SvelteElements.CE.R1920BOpts.abortK_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.abortK_inv

/-- info: 'SvelteElements.CE.R1920BOpts.Mono.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.Mono.trans

/-- info: 'SvelteElements.CE.R1920BOpts.Mono.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.Mono.refl

/-- info: 'SvelteElements.CE.R1920BOpts.nstep_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nstep_mono

/-- info: 'SvelteElements.CE.R1920BOpts.nrun_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nrun_mono

/-- info: 'SvelteElements.CE.R1920BOpts.invoke_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.invoke_mono

/-- info: 'SvelteElements.CE.R1920BOpts.domEvent_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.domEvent_mono

/-- info: 'SvelteElements.CE.R1920BOpts.pstep_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.pstep_mono

/-- info: 'SvelteElements.CE.R1920BOpts.prun_cons_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.prun_cons_ok

/-- info: 'SvelteElements.CE.R1920BOpts.prun_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.prun_mono

/-- info: 'SvelteElements.CE.R1920BOpts.prun_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.prun_inv

/-- info: 'SvelteElements.CE.R1920BOpts.compOK_append_nocomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.compOK_append_nocomp

/-- info: 'SvelteElements.CE.R1920BOpts.tstate_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.tstate_snoc

/-- info: 'SvelteElements.CE.R1920BOpts.hadd_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hadd_key

/-- info: 'SvelteElements.CE.R1920BOpts.hrem_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hrem_key

/-- info: 'SvelteElements.CE.R1920BOpts.xevs_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.xevs_proj

/-- info: 'SvelteElements.CE.R1920BOpts.nstep_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nstep_key

/-- info: 'SvelteElements.CE.R1920BOpts.nrun_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nrun_key

/-- info: 'SvelteElements.CE.R1920BOpts.dropE_ev' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.dropE_ev

/-- info: 'SvelteElements.CE.R1920BOpts.abortK_ev' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.abortK_ev

/-- info: 'SvelteElements.CE.R1920BOpts.invoke_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.invoke_key

/-- info: 'SvelteElements.CE.R1920BOpts.domEvent_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.domEvent_key

/-- info: 'SvelteElements.CE.R1920BOpts.pstep_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.pstep_key

/-- info: 'SvelteElements.CE.R1920BOpts.prun_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.prun_key

/-- info: 'SvelteElements.CE.R1920BOpts.opts_comp_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.opts_comp_calls

/-- info: 'SvelteElements.CE.R1920BOpts.added_after_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.added_after_of

/-- info: 'SvelteElements.CE.R1920BOpts.removed_not_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.removed_not_of

/-- info: 'SvelteElements.CE.R1920BOpts.opts_added_after_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.opts_added_after_called

/-- info: 'SvelteElements.CE.R1920BOpts.opts_removed_not_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.opts_removed_not_called

/-- info: 'SvelteElements.CE.R1920BOpts.invoke_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.invoke_gen

/-- info: 'SvelteElements.CE.R1920BOpts.domEvent_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.domEvent_gen

/-- info: 'SvelteElements.CE.R1920BOpts.adds_mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.adds_mono

/-- info: 'SvelteElements.CE.R1920BOpts.hadd_ls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hadd_ls

/-- info: 'SvelteElements.CE.R1920BOpts.hrem_ls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hrem_ls

/-- info: 'SvelteElements.CE.R1920BOpts.nrun_ls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nrun_ls

/-- info: 'SvelteElements.CE.R1920BOpts.domEvent_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.domEvent_reach

/-- info: 'SvelteElements.CE.R1920BOpts.reach_snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.reach_snoc

/-- info: 'SvelteElements.CE.R1920BOpts.pstep_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.pstep_reach

/-- info: 'SvelteElements.CE.R1920BOpts.prun_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.prun_reach

/-- info: 'SvelteElements.CE.R1920BOpts.reach_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.reach_new

/-- info: 'SvelteElements.CE.R1920BOpts.opts_dom_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.opts_dom_event

/-- info: 'SvelteElements.CE.R1920BOpts.passive_cannot_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.passive_cannot_cancel

/-- info: 'SvelteElements.CE.R1920BOpts.nonpassive_cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nonpassive_cancels

/-- info: 'SvelteElements.CE.R1920BOpts.aborted_not_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.aborted_not_called

/-- info: 'SvelteElements.CE.R1920BOpts.nstep_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nstep_keep

/-- info: 'SvelteElements.CE.R1920BOpts.nrun_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nrun_keep

/-- info: 'SvelteElements.CE.R1920BOpts.invoke_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.invoke_once

/-- info: 'SvelteElements.CE.R1920BOpts.once_removed_iff_invoked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.once_removed_iff_invoked

/-- info: 'SvelteElements.CE.R1920BOpts.nodup_of_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nodup_of_map

/-- info: 'SvelteElements.CE.R1920BOpts.filter_const_true' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.filter_const_true

/-- info: 'SvelteElements.CE.R1920BOpts.hostOps_ls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hostOps_ls

/-- info: 'SvelteElements.CE.R1920BOpts.hostOps_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hostOps_drop

/-- info: 'SvelteElements.CE.R1920BOpts.hostOps_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hostOps_nested

/-- info: 'SvelteElements.CE.R1920BOpts.invoke_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.invoke_quiet

/-- info: 'SvelteElements.CE.R1920BOpts.domEvent_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.domEvent_quiet

/-- info: 'SvelteElements.CE.R1920BOpts.key_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.key_inj

/-- info: 'SvelteElements.CE.R1920BOpts.onceKeys_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.onceKeys_mem

/-- info: 'SvelteElements.CE.R1920BOpts.pstep_ostep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.pstep_ostep

/-- info: 'SvelteElements.CE.R1920BOpts.prun_orun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.prun_orun

/-- info: 'SvelteElements.CE.R1920BOpts.prun_orun_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.prun_orun_new

/-- info: 'SvelteElements.CE.R1920BOpts.ainv_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.ainv_empty

/-- info: 'SvelteElements.CE.R1920BOpts.aadd_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.aadd_mem

/-- info: 'SvelteElements.CE.R1920BOpts.aadd_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.aadd_nodup

/-- info: 'SvelteElements.CE.R1920BOpts.aadd_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.aadd_has

/-- info: 'SvelteElements.CE.R1920BOpts.aadd_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.aadd_fields

/-- info: 'SvelteElements.CE.R1920BOpts.odd_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.odd_two

/-- info: 'SvelteElements.CE.R1920BOpts.even_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.even_two

/-- info: 'SvelteElements.CE.R1920BOpts.astep_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.astep_inv

/-- info: 'SvelteElements.CE.R1920BOpts.arun_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.arun_inv

/-- info: 'SvelteElements.CE.R1920BOpts.adom_invoked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.adom_invoked

/-- info: 'SvelteElements.CE.R1920BOpts.passive_action_cannot_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.passive_action_cannot_cancel

/-- info: 'SvelteElements.CE.R1920BOpts.nonpassive_action_cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nonpassive_action_cancels

/-- info: 'SvelteElements.CE.R1920BOpts.rerun_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.rerun_last

/-- info: 'SvelteElements.CE.R1920BOpts.invoke_ind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.invoke_ind

/-- info: 'SvelteElements.CE.R1920BOpts.invoke_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.invoke_ext

/-- info: 'SvelteElements.CE.R1920BOpts.invoke_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.invoke_live

/-- info: 'SvelteElements.CE.R1920BOpts.snoc_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.snoc_split

/-- info: 'SvelteElements.CE.R1920BOpts.split_c_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.split_c_unique

/-- info: 'SvelteElements.CE.R1920BOpts.hadd_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hadd_ord

/-- info: 'SvelteElements.CE.R1920BOpts.hrem_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hrem_ord

/-- info: 'SvelteElements.CE.R1920BOpts.dropE_ord' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.dropE_ord

/-- info: 'SvelteElements.CE.R1920BOpts.abortK_ord' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.abortK_ord

/-- info: 'SvelteElements.CE.R1920BOpts.nrun_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nrun_ord

/-- info: 'SvelteElements.CE.R1920BOpts.io_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.io_drop

/-- info: 'SvelteElements.CE.R1920BOpts.io_nest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.io_nest

/-- info: 'SvelteElements.CE.R1920BOpts.pstep_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.pstep_ord

/-- info: 'SvelteElements.CE.R1920BOpts.prun_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.prun_ord

/-- info: 'SvelteElements.CE.R1920BOpts.prun_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.prun_ordered

/-- info: 'SvelteElements.CE.R1920BOpts.nrun_keep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nrun_keep1

/-- info: 'SvelteElements.CE.R1920BOpts.nstep_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nstep_absent

/-- info: 'SvelteElements.CE.R1920BOpts.nrun_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nrun_absent

/-- info: 'SvelteElements.CE.R1920BOpts.nrun_removes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nrun_removes

/-- info: 'SvelteElements.CE.R1920BOpts.nrun_prov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nrun_prov

/-- info: 'SvelteElements.CE.R1920BOpts.domEvent_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.domEvent_live

/-- info: 'SvelteElements.CE.R1920BOpts.domEvent_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.domEvent_sorted

/-- info: 'SvelteElements.CE.R1920BOpts.domEvent_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.domEvent_removed

/-- info: 'SvelteElements.CE.R1920BOpts.domEvent_prov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.domEvent_prov

/-- info: 'SvelteElements.CE.R1920BOpts.domEvent_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.domEvent_once

/-- info: 'SvelteElements.CE.R1920BOpts.opts_dom_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.opts_dom_exact

/-- info: 'SvelteElements.CE.R1920BOpts.opts_dom_reaches_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.opts_dom_reaches_all

/-- info: 'SvelteElements.CE.R1920BOpts.passive_cannot_cancel_ls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.passive_cannot_cancel_ls

/-- info: 'SvelteElements.CE.R1920BOpts.nonpassive_cancels_ls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.nonpassive_cancels_ls

/-- info: 'SvelteElements.CE.R1920BOpts.hadd_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.hadd_keeps

/-- info: 'SvelteElements.CE.R1920BOpts.prun_addonly_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.prun_addonly_keeps

/-- info: 'SvelteElements.CE.R1920BOpts.first_add_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.first_add_wins

/-- info: 'SvelteElements.CE.R1920BOpts.readd_survives_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.readd_survives_abort

/-- info: 'SvelteElements.CE.R1920BOpts.pinvoke_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.pinvoke_sub

/-- info: 'SvelteElements.CE.R1920BOpts.action_listener_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.action_listener_present

/-- info: 'SvelteElements.CE.R1920BOpts.destroyed_not_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.destroyed_not_called

/-- info: 'SvelteElements.CE.R1920BOpts.action_listener_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920BOpts.action_listener_called
